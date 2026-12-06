(** Build a paired translation from the two recursive Shift packets. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import Workspace DegreeProgram.
From ManuscriptSourceCoherence Require Import UntaggedRows UntaggedNodes UntaggedView ShiftView ShiftNodes ShiftPacket.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticModelCarrier ArithmeticHornModelSubstitution ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition models e:=And(model(e 0)(e 1)(Succ(e 0)))(And(Untagged.table(width(e 0))(e 2))
 (And(model(e 3)(e 4)(Succ(e 3)))(Le(Workspace.price(width(e 0)))(e 3)))).
Lemma models_sub e s:subst_formula s(models e)=models(fun i=>st s(e i)).
Proof. unfold models,Workspace.price;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,
 Untagged.model_sub,ArithmeticTermTowerBounds.iterate_subst,width_sub;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,models_sub;unfold models,act;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H)in field r].
Lemma form_mode q l r:form(mode_shape q)l r=binary(tag q)l r.
Proof. destruct q;reflexivity. Qed.
Lemma one G e q k x y x' y' l r l' r' (F:derives G(models e))
 (K:derives G(Le k(e 0)))(X:derives G(Le(binary(tag q)x y)(e 0)))(Y:derives G(Le(binary(tag q)x' y')(e 0)))
 (L:derives G(ready(e 0)(e 2)x l))(R:derives G(ready(e 0)(e 2)y r))
 (L':derives G(ready(e 0)(e 2)x' l'))(R':derives G(ready(e 0)(e 2)y' r'))
 (A:derives G(graph(e 3)(e 4)k l l'))(B:derives G(graph(e 3)(e 4)(next q k)r r')):
 derives G(packet e k (binary(tag q)x y)(binary(tag q)x' y')).
Proof.
 assert(bin:In(mode_shape q)[pi;DegreeProgram.lambda;app])by(destruct q;cbn;auto).
 eapply(ShiftPacket.put _ _ _ _ _ (Untagged.target(mode_shape q)l r)(Untagged.target(mode_shape q)l' r')).
 - rewrite <-form_mode;eapply join_exact;[exact bin|field F|rewrite form_mode;exact X|exact L|exact R].
 - rewrite <-form_mode;eapply join_exact;[exact bin|field F|rewrite form_mode;exact Y|exact L'|exact R'].
 - eapply(ShiftNodes.joined _ q (width(e 0)));[field F| |field F|exact A|exact B].
   intros [|[|[|[|[|i]]]]];first[eapply transitive;[exact K|apply ArithmeticAdditionCancellation.extend_right]|
   exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ L))|exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ R))|
   exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ L'))|exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ R'))|destruct i;apply zero].
Qed.
Theorem assemble G e q k x y x' y' (F:derives G(models e))
 (K:derives G(Le k(e 0)))(X:derives G(Le(binary(tag q)x y)(e 0)))(Y:derives G(Le(binary(tag q)x' y')(e 0)))
 (L:derives G(packet e k x x'))(R:derives G(packet e (next q k)y y')):
 derives G(packet e k(binary(tag q)x y)(binary(tag q)x' y')).
Proof.
 eapply(ShiftPacket.take _ _ _ _ _ _ L);intros J f l l' m L0 L1 S0.
 pose proof(m _ R)as D;rewrite packet_ren,next_rename in D.
 eapply(ShiftPacket.take _ _ _ _ _ _ D);intros I g r r' n R0 R1 S1.
 pose(c:=fun i=>g(f i)).
 assert(both:mv G I c)by(intros T d;pose proof(n _ (m _ d))as h;rewrite ArithmeticDomainSyntax.rename_formula_comp in h;exact h).
 rewrite ArithmeticDomainSyntax.rename_formula_comp,packet_ren,!binary_rename.
 eapply(one _ (act c e) q _ _ _ _ _ (rn g l) r (rn g l') r').
 - pose proof(both _ F)as h;rewrite models_ren in h;exact h.
 - exact(both _ K).
 - pose proof(both _ X)as h;cbn [rename_formula] in h;rewrite binary_rename in h;exact h.
 - pose proof(both _ Y)as h;cbn [rename_formula] in h;rewrite binary_rename in h;exact h.
 - pose proof(n _ L0)as h;rewrite ready_ren,!rename_term_comp in h;exact h.
 - unfold act in R0;rewrite !rename_term_comp in R0;exact R0.
 - pose proof(n _ L1)as h;rewrite ready_ren,!rename_term_comp in h;exact h.
 - unfold act in R1;rewrite !rename_term_comp in R1;exact R1.
 - pose proof(n _ S0)as h;rewrite graph_ren,!rename_term_comp in h;exact h.
 - unfold act in S1;rewrite next_rename,!rename_term_comp in S1;exact S1.
Qed.
Print Assumptions assemble.
