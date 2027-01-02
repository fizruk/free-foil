# CHANGELOG for `free-foil`

# 0.7.0 — unreleased

This release lets substitution and the support of a term reach the payloads of patterns, such as the type annotations of binders.

Breaking changes:

- Removed `constantRelocation` and `relocateConstants`. Previously a client could obtain a `Name VoidS` for a declaration before allocating it. Use `plan` and `initial` in `Control.Monad.Free.Foil.Relocation`, apply `relocateTerm` to the type and body, then advance with `withNext`. The signature needs `Bitraversable` and the pattern needs `HasNameBinders`.
- `nameRangeSize` now returns an `Integer`. Previously, the range from `minBound` to `maxBound` counted as empty and passed artifact validation with zero declarations. Compare a list length using `nameRangeSize range == toInteger (length decls)`.
- `withFreshInBlock` returns `Left (BlockExhausted range)` when allocation fails. On success it returns `Right` of the continuation's result. The continuation receives a `FreshBinder`. Use `binderOf` to recover the `NameBinder`.
- `supportOf` is now a method of `Restrictable`. Existing imports from `Control.Monad.Free.Foil` still work. If you supply type arguments explicitly, replace `supportOf @binder @sig` with `supportOf @(AST binder sig)`.
- Removed `assertDistinct`. In the scope of `a₀`, the stored binder in `λx₀. x₀` shadows `a₀`. Weakening a reference to `a₀` under it would capture that reference. Use `withScoped` to open the body, or `withOpenedBinder` to extend a substitution. To keep the original ids, use `classifyBinder` with `withFreshExt` or `checkFreshPattern` with `withFreshPatternExt`.
- `withThinnedNameBinderList` now takes a `FreshPattern`. Check a stored list with `checkFreshPattern scope binders`, or pass the fresh pattern from `withOpenedNames` or `withOpenedTelescope`. Keeping a binder that shadows an outer name could capture a reference to that name. The continuation now gets `DExt` for both extensions.
- `unifyPatterns` and `unifyPatternsIn` can inspect stored patterns without `Distinct`. Handwritten instances can no longer assume a distinct outer scope. Compare fields with `alphaEquivUnder identity` in a common scope. Before weakening under a binder, check its freshness with `classifyBinder` or open it with `withOpenedBinder`.
- Replace `withPattern` with `withMappedPattern`. Previously, rebuilding `(x : a)` in an unrelated scope could leave `a` out of scope. Supply a map for the free names and an action on fields. For patterns of names, `withOpenedNames` refreshes the binders and extends substitutions. Handwritten `CoSinkable` instances without generic defaults also need `nameBinderListOf`.
- `verbatimTransport` now has type `PatternTransport n n`. Use `sink verbatimTransport` for a distinct extension or `renamingTransport rename` for an explicit map. `transportUnderBinder` requires `DExt` for the output binder and `transportPayload` requires `Sinkable` for the field type.
- `sinkabilityProof`, `coSinkabilityProof`, `sinkabilityProof2`, `extendRenaming`, and `extendRenamingNameBinder` now take a `Weakening n l` in place of a function `Name n -> Name l`. A copied binder can shadow a name in the target scope, so these operations cannot implement arbitrary renamings.
  - In handwritten instances, replace `w x` on a name with `weakenName w x`. Recursive calls still pass `w` unchanged. For capture-avoiding renaming, use `liftRM target rename term`. The types of `sink`, `sink1`, and `sink2` are unchanged.
- `addSubstList`, `addSubstPattern`, and `substitutePattern` return `Either ArityError` and require one argument per binder occurrence. A shortage gives `Left Missing` and a surplus gives `Left Surplus`. Previously, supplying too few arguments could raise an exception and extras were ignored. The check inspects the list spine without evaluating the arguments.
- `withRefreshedPattern`, `withFreshPattern`, and `withRefreshedPattern'` require `Payload p ~ NoPayload`. In `(x : a)` the type already needs the image of `a`. Use `withSubstitutedPattern substitutePayload scope env pat` and take the extended substitution in the continuation. To refresh every binder use `withMappedPattern freshBinder extendSubstitution sink substitutePayload scope env pat`.
- Declare `Payload` in every hand-written `CoSinkable` instance, including generic ones. For a pattern of names, enable `TypeFamilies` and write `instance CoSinkable Pat where type Payload Pat = NoPayload`. If the pattern or a subpattern contains scoped fields, declare their type and implement `withMappedPattern` and `foldrPattern` as in `Telescope`.
- Enable `TypeFamilies` for `deriveCoSinkable`, `mkCoSinkableFoilPattern`, `mkInstancesFoil`, and `mkFreeFoil`. The generated instances declare `NoPayload`. If a nested pattern has scoped fields (e.g. a telescope), write the instance by hand and delegate `withMappedPattern` and `foldrPattern` to it. Previously substitution and support skipped these fields.
- `alphaEquiv`, `alphaEquivScoped`, `alphaEquivEnv`, `alphaEquivScopedEnv`, and `bindPairs` now require `MatchPattern` instead of `UnifiablePattern`. For a pattern without payloads using the generic unification default, add `instance MatchPattern MyPattern`. If fields matter for comparison, implement `matchUnder` as in `Telescope`. Keep `UnifiablePattern` for unification and `alphaEquivRefreshed`.
- Instances of `AlphaEquiv` must implement `alphaEquivUnder`. Use `correspond` to compare names and `pairBinders` to extend the correspondence. The default `alphaEquivIn` starts with `identity` in the common outer scope.
- `addNameBinder` and `popNameBinder` now require a `FreshBinder`. Deleting a shadowing entry lost the outer binding and made `lookupName` fail.
  - For a stored `NameBinder`, replace `addNameBinder b value env` with `insertNameBinder b value env`. Keep `env` for use after leaving the body. If you need to distinguish the cases, `classifyBinder scope b` gives either `Fresh f` for `addNameBinder` and `popNameBinder`, or `Shadows h` for `shadowNameBinder`. In the latter case `shadowedName h` identifies the hidden variable in `env`.
- `withFreshBinder` now passes a `FreshBinder` to its continuation. Use `binderOf` to recover the `NameBinder`. The type of `withFresh` is unchanged.
- `substitute`, `substituteRefreshed`, `substitutePattern`, `refreshAST`, `alphaEquivRefreshed` and the `RelMonad Name (AST binder sig)` instance require `BindPayload (Payload binder) (AST binder sig)`. For a concrete binder without payloads it is solved by the instance for `NoPayload`, with nothing to write. Code that is generic in the binder carries the constraint, as it carries `CoSinkable binder`.
- `supportOf`, `supportOfScopedAST`, `freeVarsOf`, `freeVarsOfScopedAST`, `unsinkAST`, the functions that restrict a term to its support, and `freeVarsOfAnnotated` require `PayloadSupport (Payload binder)`, solved in the same way.
- The `Bifoldable` instance for `AnnSig ann sig` now requires `Foldable ann`. For example, derive `Foldable` for `newtype TypeOf t = TypeOf (Maybe t)`. Both `freeVarsOf` and `unsinkAST` now account for names used only in annotations. For cyclic annotations, compute support on an annotation-free term or use a terminating check specific to the annotation. The `ZipMatchK` instance of `ann` still determines whether annotations must match.
- `relocateTerm` and `localsOf` require `Payload binder ~ NoPayload`. They copy patterns or collect their binders without visiting terms inside them. Keep such terms in the signature, as in the MLTT example.

Fixes:

- `regionsAbove` now rejects non-positive run counts and widths, negative indices, and overflow. Use `checkedFirstRegionAbove` and `checkedNextRegion` to handle these errors explicitly.
- `stripesBelowZero` and `stripesAbove` now reject invalid sizes, negative indices, and overflow. Previously, a large index could reuse stripe zero. Use `checkedStripeBelowZero` or `checkedStripeAbove` to get an `Either StripeError NameRange` instead of an exception.
- `assertExt` now evaluates every binder in the pattern. Previously, `assertExt (undefined :: NameBinder n VoidS)` allowed a name to escape into the empty scope. Pass a defined chain of binders. The payloads may remain lazy.
- `alphaEquiv` follows outer binders when comparing types in nested telescopes. It used to reject a consistent renaming of `λ(A₀ : U). λ(x₂ : A₀). x₂` to `λ(A₁ : U). λ(x₂ : A₁). x₂`. It could also accept different types if the names in them had the same integer.
- `supportOf`, and everything built on it, count the names that occur in the payloads of binders. They took the support of a scoped term from its body alone, so `unsinkAST` could restrict a term past a name that only a binder's type uses.
- `substitute`, `substituteRefreshed` and `rbind` substitute into the payloads of binders. They entered binders with `withRefreshedPattern` (and `withFreshPattern`, `withRefreshedPattern'`), which move a payload along the binders alone, so a payload kept the names the substitution maps: substituting `b` for `a` in `λ(x : a). x` left `a` in the annotation.

New:

- `relocateTerm` checks references against the current declaration prefix and tracks local binders under each abstraction. A missing table entry can no longer pass as an unchanged free name in this operation.
- `Control.Monad.Free.Foil.Relocation` checks a reservation and resolves stored references in declaration order. Advance with `withNext` or introduce a mutually visible group with `withGroup`.
- `Control.Monad.Foil.Link` lets workers share one opening of a base environment. Only units from that opening can be linked. Each language supplies the rules for checking inputs and merging results.
- `Ref unit slot` in `Control.Monad.Free.Foil.Artifact` identifies a declaration by its checked unit and slot. Use it with `termSpellings` and `plan` when several declarations have the same display name.
- `afterImport` preserves the original allocation range of a block. It rejects imports that overlap the session or earlier imports, including unused parts of their reservations.
- `reserveRanges` in `Control.Monad.Foil.Blocks` checks a batch against the current scope and outstanding reservations. Two requests for the same range conflict even before either unit allocates a name.
- `thin` keeps the requested declarations of a fresh telescope and checks each type in its retained prefix. Use `closeAndThin` to include dependencies, and `openThinned` to restrict several terms to the same scope.
- `closeSelection` finds the declarations required by a set of names in a fresh telescope. It reports dependencies on the starting scope separately.
- For records with independent fields, use `grestrictAll` to collect missing names across fields. Use `grestrictOne` to stop at the first missing name and `gsupportOf` to combine the supports of the fields.
- `restrictTo` and `restrictToAll` report missing free names in an `AST` or `ScopedAST`, including names used only in annotations. Use `unsinkAST` if a `Maybe` result suffices.
- `Control.Monad.Foil.Restriction` provides `restrictTo` and `restrictToAll` to report one or all missing names. Implement either `restrictOne` or `restrictAll` for a `Restrictable` instance. Both give `supportOf` even under a shadowing binder. Instances for `Name` and `NameSet` report missing names directly.
- `namesOfPattern`, `extendScopePattern`, and `unsinkNamePattern` no longer require `Distinct` for the outer scope. The `CoSinkable`, `SinkableK`, and `UnifiablePattern` instances for `Telescope` no longer require `RelMonad Name` for the type of annotations.
- `GlobalName` and `LocalName` now have `Sinkable` and `SinkableK` instances. A record containing either can derive `Sinkable` generically. Use `sinkabilityProofKViaSinkable` to supply `sinkabilityProofK` for another type with one scope index.
- `weakening` witnesses a distinct extension. Use `identityWeakening` for an unchanged scope, `composeWeakening` for successive weakenings, and `underBinder` to weaken a body under a copied binder.
- `mapSubstEntries` and `nullSubstEntries` operate on the explicit entries of a substitution. `nullSubst` remains available as an alias for `nullSubstEntries`. An explicit `x ↦ x` counts as an entry.
- `insertNameBindersWith` computes an entry for each binder. For a separate list of entries, `insertNameBinders` reports `Missing` or `Surplus`. Repeated ids consume one entry per occurrence.
- `withOpenedTelescope` lets an evaluator use the value of a binder’s type both in the rebuilt telescope and in the context for the next declaration.
- Open a pattern of names with `withOpenedNames` to extend several substitutions under the same binders. For a pattern with scoped fields, use `withOpenedPattern` with the substitution for those fields.
- Both operations give a `FreshPattern`. Use `checkFreshPattern` to check a stored pattern without renaming it. Each binder must be fresh for the scope extended by all preceding binders. Thus `popNameBinders` can remove the entries without losing an outer binding.
- `withScoped` opens a `ScopedAST NameBinder sig` under a fresh binder, renaming bound occurrences when necessary. Use `withOpenedBinder` to extend a substitution and visit the original body instead.
- `Payload`, an associated type of `CoSinkable`: the fields of a pattern indexed by its own scope. Use `NoPayload` for patterns without such fields.
- `withMappedPattern`, a method of `CoSinkable`: rebuild a pattern through a map of the names outside it (a renaming, a substitution or an environment), mapping each payload with the map reached before its binder. The default, for patterns without payloads, refreshes the binders as `withRefreshedPattern` does and costs the same. `Telescope` implements it.
- `withSubstitutedPattern`, `refreshBinder` and `freshBinder`, for calling `withMappedPattern` with a substitution.
- `foldrPattern`, a method of `CoSinkable`, visits each field in its own scope. For a typed binder, replace the `foldMapPayloads` method with `foldrPattern field bind (Typed ty x) z = field ty (bind x z)`. Patterns without payloads can use the default. The derived `foldMapPayloads` folds just the fields. Use `foldrTelescope` when you also need the labels.
- `supportUnder` uses `Restrictable` to compute the names required by a pattern and its body. A disposable cache contributes no names. In `λ(x₀ : a₀). x₀`, it removes `x₀` from the support of the body before adding `a₀` from the type. Use `supportUnderWith payloadSupport` to count every stored name, as `unsinkAST` does.
- `PayloadSupport` computes the support of a field, with instances for `NoPayload` and `AST binder sig`. Neither `payloadSupport` nor `supportOf` requires `Distinct`. The identifiers collected by `payloadsSupport` alone do not distinguish free and bound names.
- `lookupSubstWith` distinguishes an explicit entry from an implicit variable and requires no `InjectName` instance.
- `sinkabilityProofKViaCoSinkable`: `sinkabilityProofK` for a pattern from its `coSinkabilityProof`, for a pattern that cannot derive `SinkableK`, such as one with payloads. `Telescope` gets a `SinkableK` instance through it, so that it can be the binder of a term.
- `BindPayload`, the class of payloads a map of names applies to, with instances for `NoPayload` and `AST binder sig`. A payload that is a term is substituted into with `substitute` (`substitutePayload`), which on the normalisation benchmark with typed binders takes 0.95–0.97 of the time of `rbind`.

Performance:

- The `zipMatchWithK` that `deriveZipMatchK` and `mkFreeFoil` generate is `INLINE`, like their `zipMatchFoldK`, and so are those of `Sum` and `Product`. At a call site with known mappings, `zipMatchWith2` then compiles to a `case` on the two values that builds only the result, instead of calling the instance's method with the mappings as closures.

# 0.6.1 — 2026-10-27

This release lets `substitute`, `alphaEquiv` and `unsafeEqAST` specialise in client code, and fixes problems found by an audit of the documentation. One of the fixes changes the types of `unsinkAST` and `nameSetSubsetOfScope`, described first.

Breaking changes:

- `unsinkAST` requires `DExt n l` instead of `Distinct l`, and `nameSetSubsetOfScope` requires `Ext n l`: the scope `l` of the term (or set) must extend the scope `n` it is restricted to. Both compare raw identifiers, which identify a name only within one chain of scope extensions, so with unrelated scopes the answer was meaningless (see [#127](https://github.com/fizruk/free-foil/pull/127)).
  - To migrate, bring `Ext n l` into scope where it is missing, e.g. with `assertExt` on the binder that leads from `n` to `l`, or from `withFresh` and `withThinnedNameBinderList`, which provide it.

Changed:

- `zipMatchWith1`, `zipMatch1`, `zipMatchWith2` and `zipMatch2` no longer require `Traversable` (or `Bitraversable`). `alphaEquiv`, `unsafeEqAST` and the functions behind them no longer require `Bitraversable` or `SinkableK`, and `alphaEquivRefreshed` requires `Bifunctor` instead of `Bitraversable`. None of them used these instances (see [#125](https://github.com/fizruk/free-foil/pull/125)).

Fixes:

- `alphaEquivRefreshed` compares patterns with `unifyPatternsIn`, as `alphaEquiv` does (through the new `unsafeEqASTIn`). It compared them with `unifyPatterns`, which compares binders only, so it accepted terms whose binders differ in a payload (such as a type annotation) that `alphaEquiv` rejects (see [#127](https://github.com/fizruk/free-foil/pull/127)).

Performance:

- `substitute`, `alphaEquiv`, `unsafeEqAST` and the functions behind them are `INLINE` wrappers around local loops, which take the instances from the wrapper. Inlined at a known signature, the loops use its instances directly. Before, they looked the instances up at every node, and a `SPECIALIZE` pragma in a client did not help: GHC split each function into a wrapper and a worker, since some of its dictionaries (such as `Distinct`) are never used at runtime, and the pragma reached only the wrapper. On the library's benchmarks, α-equivalence takes 0.54–0.91 of the time and normalisation 0.58–0.85 (see [#125](https://github.com/fizruk/free-foil/pull/125)).

New:

- `unsafeEqASTIn` and `unsafeEqScopedASTIn` compare two terms in one scope, like `unsafeEqAST`, but compare patterns with `unifyPatternsIn`, so the payloads of patterns are compared as well (see [#127](https://github.com/fizruk/free-foil/pull/127)).
- `unresolvedNamesWith` is `unresolvedNames` for the arguments of `tryConvertToASTWith`: it also takes the table of constants, so that the constants no longer count as unresolved (see [#127](https://github.com/fizruk/free-foil/pull/127)).
- `Control.Monad.Free.Foil.Internal` holds the implementation of `Control.Monad.Free.Foil`, which now has an export list. The loops behind α-equivalence, `unsafeEqAST` and `unsafeEqASTIn` (`AlphaEquivLoops`, `alphaEquivLoops`, `EqLoops`, `unsafeEqLoops`, `EqInLoops`, `unsafeEqInLoops`) are exported only from the internal module (see [#125](https://github.com/fizruk/free-foil/pull/125), [#127](https://github.com/fizruk/free-foil/pull/127)).

Documentation:

- Doc comments and README passages that the code contradicted are corrected, among them the equation given for `substituteRefreshed` and the `zipMatchK` example. Haddock links written through a module alias (such as `'Foil.sink'`) resolve, where in 0.6.0 they pointed to a nonexistent page (see [#126](https://github.com/fizruk/free-foil/pull/126)).

# 0.6.0 — 2026-10-26

This release lets `mkFreeFoil` generate most instances of a signature, and adds folds that traverse terms without rebuilding them. Several breaking changes come with it, described first.

Breaking changes:

- Scope indices have the nominal role, so `coerce` can no longer change a scope (see [#113](https://github.com/fizruk/free-foil/pull/113), [#112](https://github.com/fizruk/free-foil/issues/112)). This applies to `Name`, `NameBinder`, `Scope`, `NameSet`, `NameBinders`, `NameMap`, the first index of `Substitution`, and the types of `Control.Monad.Foil.Blocks`.
  - To migrate, compare names of different scopes by `nameId`, and move a term to an extended scope with `sink`.
- `mkFreeFoil` generates the `Bifunctor`, `Bifoldable`, `Bitraversable`, `ZipMatchK`, `ZipMatchFoldK` and `NFData` instances of every signature, and `NFData` of every binding type (see [#116](https://github.com/fizruk/free-foil/pull/116), [#118](https://github.com/fizruk/free-foil/pull/118), [#119](https://github.com/fizruk/free-foil/pull/119)).
  - To migrate, delete these instances (or the splices deriving them), or leave them out with `mkFreeFoilWith`.
  - Instances for the payload types (identifiers, positions) must now be declared before the `mkFreeFoil` splice.
- `deriveCoSinkable` takes the scope-safe pattern type, like the other `derive*` functions (see [#122](https://github.com/fizruk/free-foil/pull/122)). The old function, which takes the raw identifier and pattern types, is renamed to `mkCoSinkableFoilPattern`.
- `nameBinderListOf` is a method of `CoSinkable` (see [#110](https://github.com/fizruk/free-foil/pull/110)). A module that imports `CoSinkable(..)` and defines its own `nameBinderListOf` must hide one of them.
- `deriveZipMatchK` needs a `ZipMatchFoldK` instance for every container type applied to a zipped parameter (see [#119](https://github.com/fizruk/free-foil/pull/119)). The library provides them for lists, `Maybe`, `Either`, pairs, `NonEmpty`, `Sum` and `Product`. Derive others with `deriveZipMatchK1`.

New:

- `ZipMatchFoldK` matches two values one level deep, like `ZipMatchK`, but folds the paired components into a monoid instead of rebuilding the value (see [#119](https://github.com/fizruk/free-foil/pull/119)). `deriveZipMatchK` derives it together with `ZipMatchK`.
- `zipMatchAllK` and `zipMatchAnyK` (with `1` and `2` variants) check a relation on all or on any of the paired components (see [#121](https://github.com/fizruk/free-foil/pull/121)).
- `foldAST` folds a term bottom-up, and `hoistAST` changes its signature by a natural transformation (see [#115](https://github.com/fizruk/free-foil/pull/115)).
- `deriveCoSinkable` derives `CoSinkable` for a scope-safe pattern type (see [#122](https://github.com/fizruk/free-foil/pull/122)).
- `mkFreeFoilWith` takes `FreeFoilOptions` to choose which instances to generate (see [#116](https://github.com/fizruk/free-foil/pull/116), [#118](https://github.com/fizruk/free-foil/pull/118)).
- `zipMatchKInstance` builds a `ZipMatchK` instance from constructor fields, for Template Haskell code (see [#116](https://github.com/fizruk/free-foil/pull/116)).
- `gnameBinderListOf` lists the binders of a pattern generically (see [#110](https://github.com/fizruk/free-foil/pull/110)).

Performance:

- `nameBinderListOf` no longer traverses the pattern for the library's instances and the generated ones (see [#110](https://github.com/fizruk/free-foil/pull/110), [#123](https://github.com/fizruk/free-foil/pull/123)).
- `withRefreshedPattern` is `INLINE`, so that it specialises at a known pattern type (see [#120](https://github.com/fizruk/free-foil/pull/120)).
- `rnf` of `AST` specialises at a known signature, and is about four times faster there (see [#114](https://github.com/fizruk/free-foil/pull/114)).
- The generated signature instances are marked `INLINE`, since GHC does not inline the derived methods of a large signature (see [#116](https://github.com/fizruk/free-foil/pull/116)).
- The `ZipMatchK` instances for `Sum` and `Product` are written out instead of generic, and no longer require `Bitraversable` (or `Traversable`) of the components (see [#109](https://github.com/fizruk/free-foil/pull/109)).

# 0.5.0 — 2026-10-07

A release about *binders*. The law tests added after 0.4.0 ([#100](https://github.com/fizruk/free-foil/pull/100)) found bugs in how binders are sunk, ordered, paired and transported, and this release fixes them. The fixes change α-equivalence for patterns of several binders, so the release is major. It also generates single-binder pattern types as newtypes and removes the functions deprecated in 0.3.3 and 0.4.0.

Breaking changes:

- **The default `unifyPatterns` is structural, and it requires `GenericK`** ([#101](https://github.com/fizruk/free-foil/pull/101), [#98](https://github.com/fizruk/free-foil/issues/98)). It is the new `gunifyPatterns`. Two patterns unify when they consist of the same constructors, nested in the same way, and their binders are then paired in order. The old default compared only the binders, so it unified `(x, _)` with `(_, y)`, and the conversion check of `mltt` accepted ill-typed programs. Non-binding fields are still ignored.
  - This changes α-equivalence for every client that takes the default, and reverses the plan in the 0.3.3 entry below to make structural derivation opt-in.
  - A pattern type that takes the default and has no `GenericK` instance no longer compiles. Derive `GenericK` for it or write `unifyPatterns` by hand.
  - `mltt`, `soas` and `Impl.FreeFoilTH` of `lambda-pi` take the default. For `soas`, whose binders form a flat list, the result is the same as before.

- **`transportPayload` takes the ambient scope and requires `RelMonad Name e` instead of `Sinkable e`, and `CoSinkable (Telescope label e)` requires `RelMonad Name e` too** ([#101](https://github.com/fizruk/free-foil/pull/101), [#99](https://github.com/fizruk/free-foil/issues/99)). A refreshed binder renames the payloads after it, and renaming a payload with binders needs the scope. For instance, if `x0` is refreshed to `x1`, a later payload `λx1. x0` becomes `λx2. x1`. A hand-written `withPattern` passes the scope it holds before the payload's binder (see the recipe in the documentation of `transportPayload`), and an instance carrying payloads of type `e` adds `RelMonad Name e` to its context.
  - The new `instance RelMonad Name Name` keeps telescopes of names working.
  - `RelMonad` is now defined in `Control.Monad.Foil.Internal`. `Control.Monad.Foil.Relative` re-exports it, so imports need no change.
  - `telescopeParams` and `telescopePayloads` keep their constraints.

- **`mkFreeFoil` generates a pattern type as a `newtype` when its raw type has exactly one constructor with exactly one field, and that field is an identifier or a nested pattern**, as in `newtype Pattern = PatternVar VarIdent` ([#106](https://github.com/fizruk/free-foil/pull/106), [#85](https://github.com/fizruk/free-foil/issues/85)). Such a pattern costs no heap object of its own. Code that matches on the constructor or derives instances needs no change, but Template Haskell that `reify`s the generated type now sees a `NewtypeD` and has to accept it.

- **The deprecated functions are removed** ([#104](https://github.com/fizruk/free-foil/pull/104)). Use `sink1` instead of `sinkContainer`, and `unsafeConvertToAST` and `unsafeConvertToScopedAST` instead of `convertToAST` and `convertToScopedAST` (or `tryConvertToAST`, which reports unresolved identifiers instead of calling `error`). `deriveUnifiablePattern` is removed without a replacement: derive `GenericK` and take an empty `UnifiablePattern` instance, or write the instance by hand with `unsafeUnifyPatternBinders`, as `Language.LambdaPi.Impl.Foil` does.

New:

- `unsafeUnifyPatternBinders` pairs the binders of two patterns in order, for a hand-written `unifyPatterns` of a pattern with several binders. It is unsafe: call it only once the two patterns are known to agree on everything except the names of their binders, as `gunifyPatterns` does after its shape check and as `Language.LambdaPi.Impl.Foil` does in `lambda-pi` ([#103](https://github.com/fizruk/free-foil/pull/103), [#102](https://github.com/fizruk/free-foil/issues/102)).

Fixes:

- The generic `sinkabilityProof` no longer fails with `Non-exhaustive patterns in function sinkabilityProofK` on a term with a binder ([#101](https://github.com/fizruk/free-foil/pull/101), [#94](https://github.com/fizruk/free-foil/issues/94)). This also fixes the default `coSinkabilityProof` of every pattern that derives `CoSinkable` generically, and `transportPayload` on such a payload.

- `alphaEquiv` is correct for patterns of two or more binders ([#101](https://github.com/fizruk/free-foil/pull/101), [#95](https://github.com/fizruk/free-foil/issues/95)). It used to pair the binders of the two sides wrongly, with both false negatives and false positives (`λ[x0 x1]. x0` and `λ[x1 x2]. x2` were α-equivalent). This affected the default `unifyPatterns` of every pattern type, the conversion check of `mltt` and `isSolutionFor` in `soas`.
  - `NameBinderList`, `Telescope` and the default `unifyPatterns` pair the binders of two patterns by position, all at once, and rename the binders of the right pattern to those of the left one. A single pair of binders keeps the convention of `unifyNameBinders`.
  - `andThenUnifyPatterns` and `andThenUnifyNameBinders` no longer compose renamings. A chain of verdicts that gives two binders the same name now answers `NotUnifiable` instead of a wrong verdict. With `andThenUnifyNameBinders`, a chain of two pairs always unifies.

- The generic `withPattern`, the default for a pattern type that derives `HasNameBinders`, keeps the binders of a pattern in their order ([#101](https://github.com/fizruk/free-foil/pull/101), [#97](https://github.com/fizruk/free-foil/issues/97)). It used to put them in ascending order of names, which permuted the binders of a pattern whose names do not ascend, such as one that `substitute`, `liftRM` or `refreshAST` produces, and changed the meaning of the term. `nameBinderListOf`, `addSubstPattern`, the default `unifyPatterns` and `alphaEquivRefreshed` were affected through it. The instances that `mkFreeFoil` generates were not.

- In `lambda-pi`, `alphaEquiv` of `Impl.Foil` no longer captures a free name when a binder is already in the scope, as for a term built in a smaller scope and sunk ([#101](https://github.com/fizruk/free-foil/pull/101), [#96](https://github.com/fizruk/free-foil/issues/96)). It falls back to `alphaEquivRefreshed` in that case.

# 0.4.0 — 2026-08-29

A release about *units*: checking a module independently of its neighbours, linking the results without renaming, and storing a checked one on disk. Scope restriction, a family of $O(1)$ sinks, and a linear α-equivalence rename path come with it.

Changed:

- **Clients of `mkFreeFoil` must delete their own `Foil.CoSinkable` instances** for the generated binding types, since `mkFreeFoil` now generates a concrete one ([#87](https://github.com/fizruk/free-foil/pull/87), [#82](https://github.com/fizruk/free-foil/issues/82)). `SinkableK`, `HasNameBinders`, and `UnifiablePattern` remain the client's.

- **`withPattern`'s continuation now also receives the scope the pattern extends to**, and so do those of `withRefreshedPattern`, `withFreshPattern`, and `withRefreshedPattern'` ([#88](https://github.com/fizruk/free-foil/pull/88), [#84](https://github.com/fizruk/free-foil/issues/84)). Add the argument, and drop the `extendScopePattern` that recomputed it.

- **`mkFreeFoilConversions` now requires `Bifoldable` on each signature**, for the `tryToX` it generates. `deriveBifoldable` if a signature lacks it.

- `freeVarsOf` and `freeVarsOfScopedAST` no longer repeat a variable, and return names in ascending order of their identifiers rather than in the order the term mentions them.

- `rawFreshName` allocates `0` over a scope whose maximum is negative, leaving the negative range to explicit policy, and reports a scope holding `maxBound` as exhausted. Nothing changes on a scope without negative names.

- `convertToAST` and `convertToScopedAST` are deprecated in favour of `unsafeConvertToAST` and `unsafeConvertToScopedAST`, and `sinkContainer` in favour of `sink1`.

- `containers >= 0.6.8` is required, for `Data.IntSet.fromRange`. `binary` and `bytestring` are new dependencies, both boot libraries.

New:

- **Reserved name ranges, and linking.** `withFreshIn` allocates inside a `NameRange`, so units drawing from disjoint reservations cannot collide. `Control.Monad.Foil.Blocks` tracks that as `ExtWithin` evidence and links two units with `withDisjointUnion`, one sweep over their range sets. `checkExtScope` and `checkScopeUnion` re-mint it for a unit loaded from a cache, and are documented as a trust boundary ([#58](https://github.com/fizruk/free-foil/pull/58)).

- **Deterministic stripes.** `Control.Monad.Foil.Registry` gives each unit its own run of the name line, `registerUnit` handing out the `StripeIndex` that every reservation for that unit is derived from. A `RegionLayout` does the same for the locals of each declaration, so an edit to one file moves no name in another ([#78](https://github.com/fizruk/free-foil/pull/78), [#80](https://github.com/fizruk/free-foil/pull/80)).

- **Scope restriction.** `NameSet`, `withRestrictedScope`, `supportOf`, `withRelevantScope`, and `withThinnedNameBinderList`: a term's support, the scope it really inhabits, and a chain of binders thinned against a set of names ([#56](https://github.com/fizruk/free-foil/pull/56)).

- **Serialisation.** `Control.Monad.Free.Foil.Binary` has opt-in orphan `Binary` instances for the syntax, and `Control.Monad.Free.Foil.Artifact` the checks that loading a stored unit rests on, with relocation of its constants ([#68](https://github.com/fizruk/free-foil/pull/68), [#69](https://github.com/fizruk/free-foil/pull/69)). Decoding mints scope evidence, so both are a trust boundary.

- **Patterns carrying scope-indexed payloads.** `PatternTransport` is the sanctioned way to rebuild one, and the generic implementation now refuses such a pattern with a type error rather than mis-refreshing it silently ([#71](https://github.com/fizruk/free-foil/pull/71)). `Control.Monad.Foil.Telescope` is the worked example, and `unifyPatternsIn` with the new `AlphaEquiv` class lets payloads take part in α-equivalence ([#72](https://github.com/fizruk/free-foil/pull/72), [#79](https://github.com/fizruk/free-foil/pull/79)).

- **Conversions that report rather than crash.** `tryConvertToAST` gives the first unresolved identifier together with what was in scope there, in one pass, and `unresolvedNames` pays a second pass for all of them ([#55](https://github.com/fizruk/free-foil/pull/55)). `tryConvertToASTWith` resolves an identifier to a whole term, for constants and abbreviations ([#57](https://github.com/fizruk/free-foil/pull/57)); `convertFromASTWith` names free and bound variables separately, which a raw name alone cannot ([#59](https://github.com/fizruk/free-foil/pull/59)); and `toXIn` and its siblings allocate within a given range, so the same source elaborates to the same term ([#60](https://github.com/fizruk/free-foil/pull/60)).

- **A family of $O(1)$ sinks.** `sink1` through a `Functor` and `sink2` through a `Bifunctor`, with rewrite rules and hlint hints steering the elementwise forms towards them ([#66](https://github.com/fizruk/free-foil/pull/66)).

- `nameBinderListOf`, the `Id` and `RawName` synonyms, and `mapWithName` are exported. The `restriction` and `alphaequiv` benchmarks are new.

Performance:

- `alphaEquiv` threads the verdict's renamings down the recursion instead of applying them, which turns a quadratic rename path linear: 353 ms to 211 µs on two α-equivalent 2000-binder chains ([#81](https://github.com/fizruk/free-foil/pull/81)).

- `substitute` short-circuits the empty substitution ([#80](https://github.com/fizruk/free-foil/pull/80)).

- The binder and substitution operations are `INLINABLE`, so a downstream `SPECIALIZE` reaches through them, and the free foil's `Var` unpacks its name ([#86](https://github.com/fizruk/free-foil/pull/86), [#83](https://github.com/fizruk/free-foil/issues/83)).

Documentation:

- Every exported entity carries a `@since`, and CI fails if a new one lacks it.

- The haddocks and the READMEs are proofread. The README's documentation links pointed at a version of the GitHub Pages haddocks that no longer exists, and point at Hackage now.

# 0.3.3 — 2026-07-20

A bugfix and documentation release. Upgrading from 0.3.2 needs no work.

Fixes:

- Unifying two patterns that bind different numbers of names no longer throws `PatternMatchFail`. The `UnifiablePattern NameBinderList` instance covered only the empty/empty and cons/cons cases, and since the default `unifyPatterns` flattens every pattern to a `NameBinderList`, this was reachable from any language with patterns of differing arity: in `lambda-pi`, `alphaEquiv` on `λ_.x` and `λy.x` crashed. Such patterns are now reported as not unifiable, so the terms are not α-equivalent. The missing case went unnoticed because `Control.Monad.Foil.Internal` sets `-Wno-incomplete-patterns`.

Documentation:

- `UnifiablePattern` states what its class default compares. The default flattens both patterns to their binders, so it ignores the constructor (two patterns built from different constructors with the same number of binders unify), non-binding fields, and the nesting of sub-patterns (`(x, (y, z))` unifies with `((x, y), z)`). For most languages this is the intended α-equivalence, since what a body can refer to is exactly the pattern's binders in order, but every client gets it from an empty instance and nothing said so. The new `Control.Monad.Foil.UnifiablePatternSpec` pins the behaviour down.

- `withRefreshedPattern` and `withRefreshedPattern'` explain why they have no fast path for the case when every binder is already fresh in the ambient scope. Testing all binders at once and handing the continuation `sink` would be unsound: `addRename`'s delete is how a binder shadows an outer binding of the same raw name, and `sink` is a coercion that does not rename, so a binder can share a raw name with its own enclosing scope. `addRename` now says that its delete is not only an optimization.

Changed:

- `deriveUnifiablePattern` is deprecated. It reifies the raw (BNFC) pattern type and synthesises the scope-safe type and constructor names by prefixing `"Foil"`, and it errors on GADT constructors, so it cannot produce an instance for any pattern type `mkFoilPattern` or `mkFreeFoil` generates, nor for a hand-written pattern GADT. It has no call sites and predates the `GenericK` route clients use. Deprecated rather than removed, since `Control.Monad.Foil.TH` re-exports the module wholesale; removal is scheduled for the next major. Structural derivation of `UnifiablePattern` remains tracked in [#23](https://github.com/fizruk/free-foil/issues/23), and when it lands it will be opt-in rather than a new default, since changing the default would silently change α-equivalence for every existing client.

# 0.3.2 — 2026-07-15

An additive release: the annotation layer, the `ZipMatchK` derivers, and a set of performance improvements. Upgrading from 0.3.1 needs no work.

New:

- `Control.Monad.Free.Foil.Annotated`, a layer that annotates every node with an `ann term` built from the node's own term ([#42](https://github.com/fizruk/free-foil/pull/42), [#46](https://github.com/fizruk/free-foil/pull/46)). `Bifoldable` skips the annotation, so `alphaEquiv` is annotation-blind; `freeVarsOfAnnotated` sees the variables inside annotations that `freeVarsOf` skips. `AnnSig`'s `ZipMatchK` is derived rather than generic, since on an annotated signature it sits on a typechecker's hottest path. An annotation-blind instance must return `Just` lazily, and the module documents why a strict one is wrong.

- `Data.ZipMatchK.TH`, Template Haskell derivers for `ZipMatchK` ([#43](https://github.com/fizruk/free-foil/pull/43)). `deriveZipMatchK` zips every type parameter, `deriveZipMatchK2` the last two (for a signature with an annotation parameter), with `deriveZipMatchK1` and `deriveZipMatchKWith` for the rest. The generic instance rebuilds a `Generics.Kind` view of every node on every comparison, at a cost that grows with the number of constructors. The derived instance is flat, and on a 44-constructor signature runs `alphaEquiv` 1.8 times faster for 2.3 times less allocation. It replaces the deriver 0.3.0 dropped along with the old `ZipMatch` class.

- `sinkContainer` sinks a whole container of sinkables (an `IntMap` or `Map` of terms) in O(1) by coercion, instead of `fmap sink` over the spine ([#44](https://github.com/fizruk/free-foil/pull/44)). A `Scope` is not sinkable and a `NameMap` must stay total, both noted with the function.

- `zipmatchk` and `normalize` benchmarks ([#43](https://github.com/fizruk/free-foil/pull/43), [#45](https://github.com/fizruk/free-foil/pull/45)): `alphaEquiv` across signature sizes, and full β-normalisation of untyped λ-terms. CI builds them and does not run them.

Performance:

- `alphaEquiv` and `unsafeEqAST` no longer copy the node into a tuple before folding over it. They recurse inside the zipping functions, allocating nothing and short-circuiting on the first mismatch ([#44](https://github.com/fizruk/free-foil/pull/44)). On the benchmark, 294 µs to 217 µs and 3.1 MB to 2.8 MB with a derived instance. Behaviour is unchanged.

- `substitute`, `alphaEquiv`, `refreshAST` and friends are now `INLINABLE`, so a call site can specialise them for its own signature instead of passing dictionaries ([#44](https://github.com/fizruk/free-foil/pull/44)).

Changed:

- `soas` and `Language.LambdaPi.Impl.FreeFoilTH` derive their `ZipMatchK` instances. `Language.LambdaPi.Impl.FreeFoil` writes them out by hand, so the two implementations show both ways.

- The `base` lower bound is now `>= 4.19` (GHC 9.8). The package has required GHC 9.8 all along through `template-haskell >= 2.21`, so this only makes the bound honest, and lets Hackage's documentation builder pick a compatible GHC ([#15](https://github.com/fizruk/free-foil/issues/15)).

# 0.3.1 — 2026-07-14

A bug fix and a set of additions, all of them prompted by the projects built on free-foil. Nothing is removed or changed, so upgrading from 0.3.0 needs no work.

Fixes:

- `mkFreeFoil` and `mkFreeFoilConversions` generated ill-typed code for a raw constructor whose shape does not line up with the free foil node it becomes (see [#38](https://github.com/fizruk/free-foil/pull/38)):

  ```
  Let    ::= Pattern Term ScopedTerm        -- a term between the pattern and its scope
  LetRec ::= Pattern ScopedTerm ScopedTerm  -- one pattern binding two scopes
  ```

  - The pattern synonym's arguments and its type signature were computed by two traversals that disagreed, and the conversions had the mirror problem.
  - A constructor binding several scopes binds the same raw name in each of them, so raw-to-foil now sends that one binder into every scoped child, and foil-to-raw reads it back from the first.
  - Constructors with at most one scoped child generate exactly what they did before.
  - Reported and diagnosed by [@AbsoluteNikola](https://github.com/AbsoluteNikola), who had to vendor the generated code by hand in [free-foil-refinement-types](https://github.com/AbsoluteNikola/free-foil-refinement-types).

New functions, absorbed from the projects built on free-foil, several of which were importing `Control.Monad.Foil.Internal` to get at them (see [#40](https://github.com/fizruk/free-foil/pull/40)):

- `popNameBinder` — the inverse of `addNameBinder`, for leaving a binder.
- `withFreshNameBinderList` — a fresh binder for each element of a list, bound to it in a `NameMap`.
- `snocNameBinderList` and `concatNameBinderLists`.
- `nameBindersList`, `fromNameBindersList` and `nameMapToScope` are now exported (they existed, but were unreachable).
- With thanks to [@Probirochniy](https://github.com/Probirochniy), [@fedor-ivn](https://github.com/fedor-ivn) and [@snejugal](https://github.com/snejugal) ([free-foil-hou](https://github.com/fedor-ivn/free-foil-hou)), and to [@evermake](https://github.com/evermake), [@frog-da](https://github.com/frog-da) and [@Vikono](https://github.com/Vikono) ([free-foil-typecheck](https://github.com/evermake/free-foil-typecheck)), whose copies of these helpers carried the comment *"Should be in `Control.Monad.Foil`"*.

Documentation:

- `unifyNameBinders` renames the binder with the larger name towards the one with the smaller name. That is safe, since the renaming is pushed through a term with `liftRM`, which refreshes a binder whenever it would capture. The haddock now says so, with a test to match (see [#39](https://github.com/fizruk/free-foil/pull/39)). Raised by [@AbsoluteNikola](https://github.com/AbsoluteNikola).

# 0.3.0 — 2026-07-14

This release makes generic deriving the default way to instantiate the library:
`Sinkable`, `CoSinkable`, `UnifiablePattern` and `ZipMatchK` can now all be
derived via [`kind-generics`](https://hackage.haskell.org/package/kind-generics),
so a user-defined pattern normally needs no hand-written instances at all.
The cost is one breaking change, described first.

## Breaking changes

- The `ZipMatch` class is **removed** in favour of the kind-polymorphic `ZipMatchK`,
  and the modules are reorganised (see [#30](https://github.com/fizruk/free-foil/pull/30)):

  - `Control.Monad.Free.Foil.Generic` is replaced by `Data.ZipMatchK`
    (with `Data.ZipMatchK.Bifunctor`, `Data.ZipMatchK.Functor`,
    `Data.ZipMatchK.Generic` and `Data.ZipMatchK.Mappings`);
  - `Control.Monad.Free.Foil.TH.ZipMatch` (and its `deriveZipMatch`) is removed,
    and `Control.Monad.Free.Foil.TH` no longer re-exports it.

  To migrate, delete the `ZipMatch` instances and any `deriveZipMatch` splices,
  and keep only the `ZipMatchK` ones. Where you had

  ```haskell
  import Control.Monad.Free.Foil.Generic

  instance ZipMatchK a => ZipMatchK (TermSig a)
  instance ZipMatchK a => ZipMatch  (TermSig a) where zipMatch = genericZipMatch2
  ```

  the second instance simply goes away:

  ```haskell
  import Data.ZipMatchK

  instance ZipMatchK a => ZipMatchK (TermSig a)
  ```

  `ZipMatchK` is derived generically, so the signature needs a `GenericK` instance
  (`deriveGenericK ''TermSig` from `kind-generics-th`). Note that `kind-generics-th`
  is not on Stackage, and is not a dependency of this library: a package using
  `deriveGenericK` must depend on it itself.

- α-equivalence and refreshing now ask for more of the binder: `alphaEquiv`,
  `alphaEquivRefreshed`, `refreshAST` and `refreshScopedAST` require
  `SinkableK binder` (and `ZipMatchK sig` in place of `ZipMatch sig`).
  For binders and patterns generated by our Template Haskell, or derived generically,
  this constraint is already satisfied and no change is needed.

## Generic deriving of patterns (see [#31](https://github.com/fizruk/free-foil/pull/31))

- New `SinkableK` class, generalising both `Sinkable` and `CoSinkable`:
  a type `f n₁ n₂ … nₖ` is treated as a generalised binder with variables and terms
  in scopes `n₁, n₂, …, nₖ`. Generic (kind-polymorphic) implementations are provided
  for `sinkabilityProof` and `coSinkabilityProof`, so `Sinkable` and `CoSinkable`
  instances can be left empty.
- New `HasNameBinders` class, generalising access to the nested `NameBinder`s of a pattern.
  This is what makes a *generic* `withPattern` possible, so user-defined patterns
  no longer need a hand-written traversal.
- `UnifiablePattern` now has a default implementation via `CoSinkable`,
  so `instance UnifiablePattern MyPattern` normally suffices.
- Malformed user-defined patterns are now rejected with a readable type error
  by a separate generic check (`GValidNameBinders`), instead of failing obscurely
  deeper in the machinery. Terms (and other types) are allowed in patterns,
  as long as the binders are threaded correctly.

## New functions (see [#32](https://github.com/fizruk/free-foil/pull/32))

- `unsinkAST` — unsink an `AST` from a larger scope into a smaller one, when possible.
- `freeVarsOf` and `freeVarsOfScopedAST` — collect the free variables of an `AST`.
- `nameMapToScope` — recover a `Scope` from a `NameMap`.
- `NameMap` is now a `Functor`, `Foldable` and `Traversable`.

## Fixes

- `GValidNameBinders` no longer rejects a valid constructor that equates its scopes
  and carries more than one field (substitution now recurses through sums and products).

# 0.2.0 — 2024-10-27

- Generate [`COMPLETE` pragma](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/pragmas.html#complete-pragmas) in `mkPatternSynonyms` (see [#26](https://github.com/fizruk/free-foil/pull/26))
- Polykind `ZipMatchK` class with default generic implementation via [`kind-generics`](https://hackage.haskell.org/package/kind-generics) (see [#27](https://github.com/fizruk/free-foil/pull/27))
- New experimental TH generation for Free Foil with support for rich syntax in `Control.Monad.Free.Foil.TH.MkFreeFoil` (see [#28](https://github.com/fizruk/free-foil/pull/28))

# 0.1.0 — 2024-08-18

- Generalize functions for binders, support general patterns (see [#16](https://github.com/fizruk/free-foil/pull/16))

  - Add `withPattern` method to `CoSinkable`. It can be seen as a CPS-style traversal over binders in a pattern.
    Our Template Haskell support covers generation of `withPattern`,
    so normally the user does not have to think about it.

  - Generalize many functions to work with arbitrary patterns, not just `NameBinder`:

    - `withFreshPattern` — to
    - `withRefreshedPattern` and `withRefreshedPattern'`
    - `extendScopePattern` — extend a given scope with all binders in a given pattern
    - `namesOfPattern` — collect all names from a pattern
    - `unsinkNamePattern` — try to unsink names from a scope extended with binders from a given pattern
    - `assertDistinctPattern` — establish that extended scope is distinct (if outer scope is)
    - `assertDistinctExt` — establish that extended scope is distinct and indeed an extension

  - Implement unification for patterns in `unifyPatterns`.
    This turns out to be one of the most difficult places, especially for compound patterns.
    Implementing patterns properly on the user side not comfortable at all!
    Luckily, we provide useful helpers like `andThenUnifyPatterns` and `andThenUnifyNameBinders`,
    as well as Template Haskell support to derive `UnifiablePattern`.

  - Generalize Free Foil to support arbitrary patterns.

  - The `Foil` and `FreeFoilTH` implementations now make use of the generalized pattern support.

# 0.0.3 — 2024-06-20

- Add α-equivalence checks and α-normalization (see [#12](https://github.com/fizruk/free-foil/pull/12)):

  - `Control.Monad.Foil` now offers more helpers to work with binder renaming and binder unification.
    These helpers can be used to implement (efficient) α-equivalence.
  - In `Control.Monad.Free.Foil` general implementation of α-equivalence and α-normalization is provided.

- Add general conversion functions for free foil (see [#14](https://github.com/fizruk/free-foil/pull/14)):

  - `Control.Monad.Free.Foil` now offers `convertToAST` and `convertFromAST` functions
    enabling easier implementation of conversions raw and scope-safe representations.

- Add Template Haskell functions for free foil (see [#14](https://github.com/fizruk/free-foil/pull/14)):

  - `Control.Monad.Free.Foil.TH` contains many useful functions to generate free foil from
    a raw representation (e.g. generated via BNFC), including generation of the signature,
    convenient pattern synonyms, `ZipMatch` instance, and conversion helpers.

# 0.0.2 — 2024-06-18

- Improve TH to support parametrized data types (see [#11](https://github.com/fizruk/free-foil/pull/11))
- Split `lambda-pi` into its own package (see [#10](https://github.com/fizruk/free-foil/pull/10))
- Switch to `template-haskell >= 2.21.0.0` (to support latest Stackage Nightly)
- Fix doctests (see [#9](https://github.com/fizruk/free-foil/pull/9))

# 0.0.1 — 2024-06-08

First release, corresponding to the ICCQ 2024 paper.


