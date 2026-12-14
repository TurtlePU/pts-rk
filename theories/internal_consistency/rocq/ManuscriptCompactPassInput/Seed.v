(** A seed for the actual Code output, independent of its six-table width.
    Q(v+1) is the square of Q(v); it pays the factor 16 in Storage. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticExponentLaws
 ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticDigitBounds ArithmeticNumeralDeductions ArithmeticNumericEnvelopes ArithmeticNumericSlack
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticDiscreteOrder
 ArithmeticTermTowerBounds ArithmeticNaturalTotality.
From ManuscriptArithmeticPass Require Import RawViews DegreeProgram.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews TypingProgram.
From ManuscriptErasureLifting Require Donor Rebase.
From ManuscriptCompactPassInput Require Import Wires ScopePrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation amb:=ArithmeticNumericEnvelopes.ambient.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition base v:=Q(Succ v).
Lemma height G v:derives G(Le(base v)(it 3 v)).
Proof. do 2 apply ArithmeticExponentLaws.monotone;apply ArithmeticExponentLaws.lower. Qed.
Lemma scaled G z v t (sz:derives G(Le(numeral 32)z))(digit:derives G(Le z v))
 (physical:derives G(Le t(Q z))):derives G(Le(amb t)(base v)).
Proof.
 pose(q:=Q v).
 assert(big:derives G(Le(numeral 32)q)).
 { eapply transitive;[exact sz|];eapply transitive;[exact digit|apply(ArithmeticTermTowerBounds.increasing 2)]. }
 pose(fit:=transitive _ _ _ _ physical(ArithmeticTermTowerBounds.monotone 2 G z v digit)).
 assert(succ:derives G(Le(Succ t)(Add q q))).
 { eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
   apply ArithmeticAdditionOrder.monotone;[exact fit|apply ArithmeticDigitBounds.positive]. }
 eapply transitive;[apply ArithmeticProductComparison.monotone;[apply reflexive|exact succ]|].
 eapply left_equality with(s:=Mul(numeral 32)q).
 - eapply transitivity;[apply multiplication_left,symmetry;exact(ArithmeticNumeralDeductions.add 16 16 G)|].
   eapply transitivity;[apply ArithmeticMultiplicationLaws.distribute_left|apply symmetry,ArithmeticMultiplicationLaws.distribute_right].
 - eapply right_equality with(t:=Mul q q);[|apply ArithmeticProductComparison.left_monotone,big].
   apply symmetry;eapply transitivity;[apply exponential,arithmetic,exponent_successor|apply ArithmeticExponentLaws.sum].
Qed.
Lemma ambient_wire G z T n s v t (scoped:derives G(sc z T n s))(digit:derives G(Le z v))
 (physical:derives G(Le t(Q z))):derives G(Le(amb t)(base v)).
Proof.
 eapply(scaled _ z _ _);[|exact digit|exact physical]. eapply transitive;[apply ArithmeticPairDeductions.tag_bound|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ scoped)].
Qed.
Definition exact_seed v n:=Q(Add(base v)n).
Lemma paid_code G V H W R n t y (six:derives G(TypingProgram.model V R(Succ W)H))(raw:derives G(old W R))
 (code:derives G(erases V H n t y)):derives G(Le y(Q(amb t))).
Proof.
 eapply(Donor.aux G(Donor.width(Add n t)));intros J f mv P L dst recv.
 pose proof(mv _ six)as six';rewrite model_ren in six'.
 pose proof(mv _ raw)as raw';rewrite Allocation.old_ren in raw'.
 pose proof(mv _ code)as code';rewrite erases_ren in code'.
 pose(room:=reflexive J(rename_term f(Donor.width(Add n t))));rewrite Donor.width_ren in room at 1.
 pose(a:=Donor.start _ _ _ _ _ _ _ _ _ _ _ _ raw' six' dst recv room(reflexive _ _)code').
 cbn [rename_formula];change(derives J(Le(rename_term f y)(Q(rename_term f(amb t)))));rewrite ArithmeticNaturalTotality.ambient_rename.
 exact(Rebase.paid_bound _ _ _ _(reflexive _ _)(and_right _ _ _ a)).
Qed.
Theorem erased G z T V H W R d n s h x y c v B L A P u
 (source:derives G(old z T))(full:derives G(sc z T n s))(marks:derives G(sc z T n h))
 (passes:derives G(table V W R H))(service:derives G(old W R))(row:derives G(pass V H d s h x y c))
 (digit:derives G(Le z v))(six:derives G(TypingProgram.model B P(Succ A)L))(raw:derives G(old A P))
 (code:derives G(erases B L n x u)):derives G(Le u(exact_seed v n)).
Proof.
 pose(wires:=Wires.from_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ source full marks passes service row).
 eapply transitive;[exact(paid_code _ _ _ _ _ _ _ _ six raw code)|].
 do 2 apply ArithmeticExponentLaws.monotone;eapply transitive;[exact(ambient_wire _ _ _ _ _ _ _ full digit(and_left _ _ _ wires))|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Print Assumptions height.
Print Assumptions ambient_wire.
Print Assumptions erased.
