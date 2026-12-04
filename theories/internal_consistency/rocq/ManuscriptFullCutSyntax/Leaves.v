(** The replay's surviving index is a witness of bump k new old. Reuse its
    two actual Natural rows with the full replacement in the original checker. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticIndexBump
 ArithmeticCallArguments ArithmeticCallCongruence ArithmeticNaturalInjectivity.
From ManuscriptFullCutSyntax Require Bank.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation num X P a i:=(fact P(Succ X)Natural[a;i]).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation var:=(unary TVar).
Local Abbreviation sort0:=(unary TSort).
Theorem sort G B X P k u a b i (bank:Bank.frame G B X P k u)
 (old:le G(sort0 a)B)(num0:derives G(num X P a i))(same:derives G(Eq a b)):
 derives G(Bank.cut X P k u(sort0 a)(sort0 b)).
Proof.
 eapply Bank.endpoints;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same]|].
 exact(ArithmeticSubstitutionConstructors.copy G false X P k u a i(Bank.model0 bank)(Bank.code bank)
  num0(eq_reflexivity _ _)(Bank.address _ _ _ _ _ _ _ _ bank old old)).
Qed.
Theorem survivor G B X P k u a b i j (bank:Bank.frame G B X P k u)
 (old:le G(var a)B)(new:le G(var b)B)(left:derives G(num X P a i))(right:derives G(num X P b j))
 (bump:derives G(ArithmeticIndexBump.bump k j i)):
 derives G(Bank.cut X P k u(var a)(var b)).
Proof.
 eapply or_elim;[exact bump| |].
 - pose(h:=here G(And(Le(Succ j)k)(Eq i j))).
   pose(nj:=two_equal _ _ _ _ _ _ _ _
    (eq_reflexivity _ _)(and_right _ _ _ h)(under _ _ _ left)).
   pose(eq:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _
    (under _ _ _(Bank.model0 bank))nj(under _ _ _ right)).
   eapply Bank.endpoints;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eq]|].
   exact(ArithmeticSubstitutionConstructors.copy _ true X P k u a j(under _ _ _(Bank.model0 bank))
    (under _ _ _(Bank.code bank))nj(and_left _ _ _ h)(under _ _ _(Bank.address _ _ _ _ _ _ _ _ bank old old))).
 - pose(h:=here G(And(Le k j)(Eq i(Succ j)))).
   pose(nj:=two_equal _ _ _ _ _ _ _ _
    (eq_reflexivity _ _)(and_right _ _ _ h)(under _ _ _ left)).
   exact(ArithmeticSubstitutionConstructors.above _ X P k u a j b(under _ _ _(Bank.model0 bank))
    (under _ _ _(Bank.code bank))nj(under _ _ _ right)(and_left _ _ _ h)
    (under _ _ _(Bank.address _ _ _ _ _ _ _ _ bank old new))).
Qed.

Theorem selected G B X P k u a i y (bank:Bank.frame G B X P k u)(old:le G(var a)B)
 (idx:derives G(num X P a i))(hit:derives G(Eq i k))(operand:derives G(Eq u y)):
 derives G(Bank.cut X P k u(var a)y).
Proof.
 pose(at_k:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)hit idx).
 eapply Bank.endpoints;[apply eq_reflexivity|exact operand|].
 exact(ArithmeticSubstitutionConstructors.selected _ _ _ _ _ _ (Bank.model0 bank)(Bank.code bank)
  at_k(Bank.address _ _ _ _ _ _ _ _ bank old(Bank.operand bank))).
Qed.
Print Assumptions survivor.
Print Assumptions selected.
Print Assumptions sort.
