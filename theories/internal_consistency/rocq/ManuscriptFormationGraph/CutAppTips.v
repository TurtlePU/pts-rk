(** The weakened traversal inherits the destination of the actual cut prefix. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutAppBase CutSpine CutFrames CutCodomain CutBranches.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition prefix(w:env):env:=fun i=>nth i[w 8;w 9;w 10;w 11;w 12] Zero.
Definition borrowed(e w:env):env:=fun i=>nth i[e 12;e 13;w 10;w 11;w 7] Zero.
Theorem certified G mode e w tape seed
 (geometry:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (spine:derives G(CutFrames.traces mode e w tape seed)):
 derives G(CutSpine.certified e(CutSpine.tip w)).
Proof.
 pose(root:=and_left _ _ _ geometry).
 destruct mode.
 - exact(CutAppBase.tip _ true _ _ _ _ _ root(and_right _ _ _ spine)).
 - pose(g:=and_right _ _ _ geometry).
   pose(r:=and_right _ _ _ spine);pose(h:=and_right _ _ _ r).
   pose(cut:=CutAppBase.tip _ true _ _ _ _ _ root(and_left _ _ _ h)).
   pose(eq:=and_left _ _ _(and_right _ _ _ g));pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ g)))).
   pose(operand:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) eq(and_left _ _ _(and_right _ _ _(and_right _ _ _ setup)))).
   pose(bounds:=CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
   assert(base:derives G(CutSpine.certified e(CutSpine.tip(borrowed e w)))).
   { apply CutSpine.certify;[|exact(fst(fst bounds))|exact(snd(fst bounds))].
     intros [|[|[|[|[|i]]]]] idx;try lia.
     3:exact(CutAppBase.field _ _ (prefix w) 2 ltac:(lia) cut).
     3:exact(CutAppBase.field _ _ (prefix w) 3 ltac:(lia) cut).
     all:eapply transitive;[|exact wb];first[exact(fst(fst bounds))|exact(snd(fst bounds))|exact(and_left _ _ _ r)]. }
   exact(CutAppBase.tip _ false _ _ _ _ _ base(and_right _ _ _ h)).
Qed.
Print Assumptions certified.
