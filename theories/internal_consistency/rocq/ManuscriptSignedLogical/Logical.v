(** Write symmetry and transitivity on the prescribed six table. Independent
    choices of the erased midpoint agree by functionality of the two Code rows. *)
From Stdlib Require Import List Lia.
From ManuscriptPricedErasure Require Price Erasure.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunction.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation fstrow r:=(and_left _ _ _ r).
Local Abbreviation sndrow r:=(and_left _ _ _(and_right _ _ _ r)).
Local Abbreviation edge r:=(and_left _ _ _(and_right _ _ _(and_right _ _ _ r))).
Local Abbreviation charge r:=(and_right _ _ _(and_right _ _ _(and_right _ _ _ r))).
Local Lemma erase_bound G W R V H n A x b
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (code:derives G(fact H(Succ V)Code[n;A;x]))(fit:le G A b):le G x(it 384 b).
Proof.
 pose(f:=fun p=>Double.ceiling(Price.height p)).
 eapply transitive;[exact(Erasure.bound _ _ _ _ _ _ _ _ b raw six code
    (transitive _ _ _ _ fit(ArithmeticTermTowerBounds.increasing 2 G b)))|].
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (f(Var 0)) G(fun _=>b)b(fun _=>reflexive _ _))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Local Lemma space G b z(pay:le G(it 674 b)z):le G(Workspace.price(it 384 b))z.
Proof. unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone (256+384) 674 ltac:(lia) G b)pay). Qed.
Theorem reverse G W R V H n A B z b x y ep
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (old:derives G(Evidence.rows V H b n A B x y ep))(depth:le G n b)(afit:le G A b)(bfit:le G B b)
 (fee:le G(it 674 b)z)(vr:le G z V):derives G(Evidence.packet V H z n B A).
Proof.
 pose(arg:=fun i=>nth i[n;ep;x;y]Zero). pose(b0:=it 384 b).
 pose(xp:=erase_bound _ _ _ _ _ _ _ _ _ raw six(fstrow old)afit).
 pose(yp:=erase_bound _ _ _ _ _ _ _ _ _ raw six(sndrow old)bfit).
 pose(pay:=space _ _ _ fee).
 assert(small:Workspace.small G arg b0).
 { intros [|[|[|[|i]]]];cbn [arg nth];try assumption;try solve[destruct i;apply zero].
   all:eapply transitive;[first[exact depth|exact(charge old)]|apply ArithmeticTermTowerBounds.increasing]. }
 pose(row:=EquationStorage.store G V R(Succ W)H b0 EquationProgram.sym arg six small(transitive _ _ _ _ pay vr)
   (and_intro _ _ _ (edge old)(eq_reflexivity _ _))(eq_reflexivity _ _)).
 exact(Evidence.put _ _ _ _ _ _ _ _ _ _ (sndrow old)(fstrow old)(fst row)
  (transitive _ _ _ _ (EquationStorage.field _ _ _ _ _ _ row 1)pay)).
Qed.
Theorem join G W R V H n A B C z b x u v y p q
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lhs:derives G(Evidence.rows V H b n A B x u p))(rhs:derives G(Evidence.rows V H b n B C v y q))
 (depth:le G n b)(afit:le G A b)(bfit:le G B b)(cfit:le G C b)
 (fee:le G(it 674 b)z)(vr:le G z V):derives G(Evidence.packet V H z n A C).
Proof.
 pose(eq:=ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ six raw (sndrow lhs)(fstrow rhs)).
 assert(right:derives G(fact H(Succ V)Tree[n;q;u;y])).
 { eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ eq)|apply eq_reflexivity|exact(edge rhs)]. }
 pose(arg:=fun i=>nth i[n;p;q;x;u;y]Zero). pose(b0:=it 384 b).
 pose(xp:=erase_bound _ _ _ _ _ _ _ _ _ raw six(fstrow lhs)afit).
 pose(up:=erase_bound _ _ _ _ _ _ _ _ _ raw six(sndrow lhs)bfit).
 pose(yp:=erase_bound _ _ _ _ _ _ _ _ _ raw six(sndrow rhs)cfit).
 pose(pay:=space _ _ _ fee).
 assert(small:Workspace.small G arg b0).
 { intros [|[|[|[|[|[|i]]]]]];cbn [arg nth];try assumption;try solve[destruct i;apply zero].
   all:eapply transitive;[first[exact depth|exact(charge lhs)|exact(charge rhs)]|apply ArithmeticTermTowerBounds.increasing]. }
 pose(row:=EquationStorage.store G V R(Succ W)H b0 EquationProgram.trans arg six small(transitive _ _ _ _ pay vr)
   (and_intro _ _ _ (edge lhs)(and_intro _ _ _ right(eq_reflexivity _ _)))(eq_reflexivity _ _)).
 exact(Evidence.put _ _ _ _ _ _ _ _ _ _ (fstrow lhs)(sndrow rhs)(fst row)
  (transitive _ _ _ _ (EquationStorage.field _ _ _ _ _ _ row 1)pay)).
Qed.
Print Assumptions reverse.
Print Assumptions join.
