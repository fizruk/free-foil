# mltt

A minimal Martin-Löf type theory, implemented via the free foil.

This is the third demo language in this repository, after `lambda-pi` and `soas`,
and it exists for a different reason than either. `lambda-pi` shows the same
calculus implemented four times, in increasing order of automation; `soas` is the
demanding client that pushes on metavariables and matching. `mltt` is meant to be
a language you could plausibly *write something in*: it type checks, and it is
the language a module and namespace layer is going to be built on top of.

## What is in it

The core is deliberately small.

- One universe `𝕌`, with type-in-type. The demo is about scoping, not about
  consistency, so `nf` can diverge on a well-typed term.
- `Π`, `Σ`, the identity type `Id`, and the unit type `𝟙` with its element `tt`.
- λ-abstraction, application, pairs, **and their eliminators**: `π₁`, `π₂`, and
  `J`. The `lambda-pi` demo has pair construction and no eliminator, which is
  a gap this demo does not repeat.
- **Pattern binders**: `_`, a variable, and a pair pattern, nested arbitrarily.
  This is what makes the demo exercise free foil's custom-pattern layer rather
  than a flat list of binders.
- `let`, type ascription `(t : A)`, and the non-dependent sugar `A → B` and
  `A × B`.
- Top-level definitions, unfolded by δ-reduction.

λ is written `λ x ⇒ e`, and binders come in groups: `λ a b c ⇒ e` is sugar
for the nested λs, and `Π (a b c : Nat) → B` for the nested Πs with the type
repeated. Both desugar in the parser, so neither the abstract syntax nor the
printed form a content hash is taken over records which spelling was written.
Not `λ x . e`, because a dot inside an identifier is part of the identifier.
`Nat.zero` is one token, so the parser never has to decide whether a dot
qualifies a name or separates a binder from a body. And
not `λ x → e`, so that the arrow of a λ-abstraction is not read as the arrow
of a Π-type; both turn up in one expression often enough for the distinction
to be worth seeing. Declarations are laid out rather than punctuated, and a
`namespace` block is opened by indenting under it.

Conversion is naive: both sides are normalised and compared with the library's
`alphaEquiv`. `nf` does contract η, which is what makes `plus zero n` and `n`
convertible for the Church numerals; η as an *expansion* would need types, and
the evaluator here is untyped.

## What is deliberately not here

The package exists to exercise free foil's scope handling, and to be the thing a
module and namespace layer is built on. Everything below is out of scope, and
most of it is somebody else's work elsewhere in this ecosystem rather than a gap
waiting to be filled here.

- **Elaboration and type-annotated terms.** The checker returns a type and
  throws away everything else: no elaborated output term, no implicit
  arguments, no inserted coercions. The library's scope-indexed annotation
  layer (`Control.Monad.Free.Foil.Annotated`) is not used.
- **Normalisation by evaluation.** Conversion normalises both sides and
  compares them. No closures, no delayed substitutions, no readback.
- **A generic typing algebra.** The rules are hand-written for this one
  signature. Deriving a checker from per-constructor typing rules, and the
  Pfenning recipe that picks the judgement, are a separate line of work.
- **Metavariables, unification, and matching.** No holes and no `?m`. Generic
  second-order matching, higher-order preunification, and pattern unification
  over free foil are Kudasov, Starikov, Ivanov, and Afliatonov's
  ([UNIF 2025](https://hal.science/hal-05148806)), implemented in
  [`free-foil-hou`](https://github.com/fedor-ivn/free-foil-hou).
- **Data types, recursion and termination.** There are no declarations, no
  eliminators beyond `π₁`, `π₂` and `J`, and nothing is checked for
  termination or positivity.
- **Consistency.** Type-in-type is deliberate, so `nf` can diverge on a
  well-typed term.
- **Good errors and speed.** Source positions are carried through the AST but
  never printed; `let` substitutes rather than sharing; `conv` normalises both
  sides in full. Nothing here has been measured.

Refinement of a telescope and interned qualified names are not in this list.
They are not out of scope: they are what comes next, and what is here was built
to carry them.

## The module layer

A module is introduced by a `module` header and runs to the next one. It
declares namespaces, imports other modules, and marks declarations private.

Usually a module is a file, and the interpreter takes any number of files; but
nothing requires it, and the example below puts two modules in one file so
that the whole of it can be read at once. Build order is computed over every
module the interpreter was given, wherever it came from, so a file may import
a module declared in another file, or, as here, later in the same one.

```
module Prelude

namespace Nat where
  private def twice : Π (A : 𝕌) → (A → A) → A → A
    := λ A ⇒ λ f ⇒ λ x ⇒ f (f x)

  def quadruple : Π (A : 𝕌) → (A → A) → A → A
    := λ A ⇒ λ f ⇒ twice A (twice A f)

  -- A namespace may contain a namespace.
  namespace Extra where
    def octuple : Π (A : 𝕌) → (A → A) → A → A
      := λ A ⇒ λ f ⇒ quadruple A (quadruple A f)

module Client
import Prelude

open Nat
compute quadruple 𝟙 (λ x ⇒ x) tt
```

A namespace has nothing to do with the file a declaration lives in: `module
Data.Nat` may declare `namespace Peano`, and importers then write
`Peano.zero`. The module name orders the build; the namespace qualifies the
name.

Within a module, each fully qualified name can be defined only once.
For example, after `def x` in `namespace N`, a second `private def N.x`
at the top level is a duplicate. Different namespaces may each define
`x`. A local definition may shadow a name brought in by `import` or `open`.
The REPL allows redefinition and earlier terms keep their original bindings.

**The point of the layer is that visibility is a property of a name table and
of nothing else.** A top-level definition is an ordinary `Foil.Name` whose
entry in a `NameMap` says what it unfolds to. Making a declaration `private`
removes a spelling from `Language.MLTT.Resolve`'s table; it does not touch the
term, the scope, or the definition map. So a client cannot *name* a private
helper and can still *reduce* through it:

```
$ stack run mltt -- prelude-and-client.mltt
module Prelude
  ✓ defined Nat.twice
  ✓ defined Nat.quadruple
module Client
  ↦ tt                          -- computing Nat.quadruple unfolded Nat.twice
  ✗ not in scope: Nat.twice     -- but the client cannot write it
```

That distinction is the reason narrowing belongs above free foil rather than
inside it, and `Language.MLTT.Resolve` is where it lives: nothing in that
module mentions a scope, a `Foil.Name`, or the kind `S`.

### Checking independent source modules

Suppose `a` and `b` both import a module checked in `env`, and `c`
imports both of them. With `Language.MLTT.Link` imported as `Link`,
we can check the three resolved modules in two waves.

```haskell
Link.withBase env $ \base -> do
  left  <- Link.checkUnit base (StripeIndex 1) a
  right <- Link.checkUnit base (StripeIndex 2) b
  linked <- Link.linkUnits left right
  Link.withUnit linked $ \env' -> Link.withBase env' $ \next ->
    Link.unitResults <$> Link.checkUnit next (StripeIndex 3) c
```

Here stripes 1–3 are free in `env`. We can run the first two checks on
separate threads. Both workers must receive the same `base`. Opening
`env` twice would give incompatible units. The linker also rejects
overlapping stripes and duplicate module names.

## Module parameters, and the `over` clause

A module may take parameters. Every declaration is checked with them in scope,
and leaves the module *discharged* over exactly the ones it turns out to use.

```
module Monoid (A : 𝕌) (unit : A) (mul : A → A → A)

def square over (A, mul) : A → A := λ x ⇒ mul x x
def neutral over (A, unit) : A := unit
def id : 𝟙 → 𝟙 := λ x ⇒ x
```

```
module Monoid
  ✓ defined square over (A, mul)
  ✓ defined neutral over (A, unit)
  ✓ defined id
```

`id` uses no parameter, so it is discharged over nothing and stays an
ordinary constant. `neutral` is discharged over `A` even though its body
mentions only `unit`: keeping `unit` puts `unit`'s type into the discharged
type, and that type is `A`. Relevance is upward closed in the telescope.

A declaration is closed at the point it is defined, and not when the module
ends, so nothing has to be rewritten when the module ends. Inside the module
the parameters are *put back on use*, so a later declaration reads as if none
of that had happened:

```
def squareNeutral over (A, unit, mul) : A := square neutral
```

This elaborates to `square A mul (neutral A unit)`. Note that `square` and
`neutral` were closed over different parameters, so there is no single
telescope being reinstated: each reference gets back what that declaration
took. Because the arguments really are there afterwards, they count as uses,
which is why `squareNeutral` comes out closed over all three without saying so.

Putting them back is elaboration and not textual replacement, so a local binder
of the same name shadows the declaration:

```
def shadowing : 𝟙 → 𝟙 := λ square ⇒ square
```

is the identity and is closed over nothing. A client gets no such help, and
wants none: it is applying a closed constant to a monoid of its choosing.

The `over` clause is optional and it never changes what is discharged. The
computed set is authoritative, and the clause is *checked against it*:

```
✗ declared: over (mul)
    actual: over (A, mul)
```

It is spelled `over` and not `uses` on purpose. rzk has a `uses` clause, and it
is a different thing: mandatory, and listing the implicit assumptions of a
definition rather than the parameters of its module.

To discharge a declaration, `closeSelection` starts with the free names of
its type and value and follows dependencies through the parameter types.
For example, keeping `(unit : A)` also requires `A`. The parameter block
passed to `withThinned` is fresh, so the selected parameters keep their
original names and order.

`withThinned` restricts each retained type to the prefix before its binder.
We restrict the declaration's type and value to the resulting scope and
build the Π- and λ-abstractions together. The number of traversals of the
body is independent of the number of parameters.

## Named telescopes and `include`

A parameter block can be declared once and reused. A `telescope` declaration is
a unit of its own, beside the modules, and it binds nothing: what it names is a
module header and not a term.

```
telescope Monoid (A : 𝕌) (unit : A) (mul : A → A → A)

module CommMonoid include Monoid
def square : A → A := λ x ⇒ mul x x

module Group include Monoid (inv : A → A)
def undo : A → A := λ x ⇒ mul x (inv x)
```

The included fields come first in the including module's telescope, before the
parameters it declares itself, and one of its own may mention them: `inv : A →
A` above resolves only because `A` came from `Monoid`. Everything downstream is
unchanged, so `undo` is discharged over `(A, mul, inv)` exactly as if the three
had been written out.

A telescope may itself include telescopes, so a theory can extend a poorer one:
`telescope Monoid include Semigroup (unit : A) …` is the monoid block built on
the semigroup block, and `examples/theories.mltt` runs the hierarchy Semigroup,
Monoid, CommMonoid, Group in the manner of Pollack's records and Sterling's
Pterodactyl. Telescope includes are expanded first, in dependency order over
the declared telescopes, and a cycle is reported by name.

An include is resolved before the module is checked, so what reaches the checker
is an ordinary parametrised module. That is also what makes an include behave
like an import for the cache: a module's content hash is taken over its resolved
header, so changing a telescope rebuilds every module that includes it.

A telescope is elaborated afresh in each including module, so two includers share
nothing but the source they were written in. Instantiation is application: what
leaves an including module is a closed constant, and there is no `interpretation`
command because there is nothing for one to do.

An include may **refine** the telescope, fixing fields to values. The residual is
again a telescope, the same block with fewer variables in it:

```
module NatMonoid include Monoid / {A := Nat}
def twice : A → A := λ x ⇒ mul x x        -- discharged over (mul), not (A, mul)

module NatAdd include Monoid / {A := Nat, unit := zero, mul := plus}
def sum4 : Nat → Nat := λ x ⇒ mul (mul x x) (mul x x)   -- over nothing
```

A fixed field is *manifest*: an abbreviation rather than a variable, so nothing
is discharged over it, and fixing every field is what an instance is. So `sum4`
above is a plain constant that a client applies to its argument alone.

The header is elaborated after the module's imports, so a refinement may use what
they bring in, which is why `import Church` reads *below* the `include` that
uses `Nat`. That order is the wrong way round for a reader, and worth fixing: the
literature this follows puts imports first, since in Agda and in ML signatures a
parameter block comes after them.

A supplied value is elaborated in the including module's own scope, before any of
the block's binders, so it cannot mention a field that is still a variable. That
is the admissibility condition, and it holds by scoping rather than by a test:
`Monoid / {A := Nat, unit := mul}` reports that `unit` depends on `mul`, which is
not fixed. It also means the fixed fields have to be closed under what they
depend on. Fixing `unit` while `A` is a variable is refused, since `unit : A`.
Values are checked against the fields' declared types.

The parameters of a module form a labelled telescope. `Language.MLTT.Telescope`
uses `Control.Monad.Foil.Telescope` with parameter names as labels and types
as payloads. In `(A : 𝕌) (x : A)`, `withMappedPattern` visits `𝕌` before
binding `A`. It then uses the extended map to visit the type of `x`, so
renaming `A` also renames its occurrence in that type.

`examples/theories.mltt` puts the layer to work: a `Monoid` telescope carrying
associativity and both unit laws, two lemmas proved once from those laws, and
the Church numerals under addition as an instance that discharges every law by
`refl`. Using a lemma at the instance is then application, and no command
registers anything anywhere. The two lemmas need different fields, one the
associativity and the other the unit and its law, so each is applied to what it
took and to nothing else.

The idea is not new here. The framing followed is Jon Sterling's, in the
[Pterodactyl worklog](https://www.jonmsterling.com/01HC/), where a theory
expression denotes a telescope and refining a field leaves the remaining fields
as a telescope again, and that framing inherits in turn. Telescopes are
[de Bruijn's](<https://doi.org/10.1016/0890-5401(91)90066-B>), and labelling
their fields, so that a block can be declared once and projected from, is what
[dependent record types](https://doi.org/10.1007/s001650200018) are, with
[manifest fields](https://doi.org/10.1007/978-3-642-02444-3_15) for the refined
case, which is not implemented here. What is new is only that the telescope is a
scope-safe pattern rather than a construction on raw syntax.

## Running it

```sh
stack run mltt -- haskell/mltt/examples/core.mltt haskell/mltt/examples/modules.mltt
```

With no arguments the interpreter reads a program on standard input. Inside a
module it understands three commands:

```
def id : Π (A : 𝕌) → A → A := λ A ⇒ λ x ⇒ x

check id : Π (A : 𝕌) → A → A

compute id 𝟙 tt
```

## How it is put together

| Module | What it holds |
|---|---|
| `grammar/MLTT/Syntax.cf` | The BNFC grammar. The source of truth for the raw syntax; everything under `src/Language/MLTT/Syntax/` is regenerated from it on every `configure`. |
| `Language.MLTT.FreeFoilConfig` | The `FreeFoilConfig` that drives the Template Haskell. One term sort, with `Pattern'` as the binding type. |
| `Language.MLTT.Impl.Generated` | Where `mkFreeFoil` and `mkFreeFoilConversions` are spliced, plus the instances they need that Template Haskell does not supply. |
| `Language.MLTT.Eval` | Reduction: pattern matching as a substitution, `whnf`, `nf`, `conv`, and the desugaring of `→` and `×`. |
| `Language.MLTT.Typecheck` | A bidirectional type checker. |
| `Language.MLTT.Resolve` | Name resolution: paths, name tables, `open`, and the free identifiers of a raw term. Deliberately free of any dependency on the foil. |
| `Language.MLTT.Telescope` | The labelled telescope, a foil pattern with a label and a payload per binder; module parameters as an instance of it, discharge over the fields a declaration uses, and the check of an `over` clause against that set. |
| `Language.MLTT.Impl` | The interpreter: build order, modules, declarations, the growing top-level scope, and printing. |
| `Language.MLTT.Link` | Checking and linking independent source modules over a shared environment. |

Two things are worth reading for the design rather than for the type theory.

**Opening a binder at one fresh variable.** To check `λ p ⇒ e` against
`Π (q : A) → B`, the checker allocates a *single* fresh variable and opens both
`p` and `q` at it, via `instantiate`. The two patterns need not have the same
shape, and neither needs to bind anything, so `λ (x, y) ⇒ e` against
`Π (z : Σ …) → B` and `λ _ ⇒ e` against `Π (z : A) → B` are the same rule. The
alternative, relating the two patterns' binders directly, cannot work, since
they may bind different numbers of names.

**A top-level constant is an ordinary name.** A `def` extends the ambient scope
with one more `Foil.Name`, whose entry in a `NameMap` says what it unfolds to.
That makes the top-level environment a growing foil scope, which is one of the
two candidate designs for a global environment. The alternative is a signature
node carrying an interned identifier, so that a top-level entry is a genuinely
closed term. Nothing here commits to either yet, and the `Display` map in
`Language.MLTT.Impl` is the seed of the interner that both would need.
