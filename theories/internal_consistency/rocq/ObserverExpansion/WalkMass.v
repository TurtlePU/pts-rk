(** Project the actual formation row from any measured witness, in the
    identical finite cost table. Its shorter call fits even at the input width. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export Envelope.
From PTSrk.SelfConsistency Require Import ArithmeticStructuralCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma shorter G b q d p k:derives G(Le(request(fm b q p))(request(wt b q d p k))).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[destruct b;apply ArithmeticNumeralDeductions.order;cbn;lia|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply zero]. Qed.
Lemma budget G U K b q d p k (P:derives G(ask K U(wt b q d p k))):
 derives G(Le(request(fm b q p)) U).
Proof. eapply transitive;[apply shorter|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ P)]. Qed.
Definition target b:=ask(Var 5)(Var 4)(fm b(Var 0)(Var 2)).
Lemma at_fields b z q d p k:result target b z [q;d;p;k]=ask(z 1)(z 0)(fm b q p).
Proof. unfold result,target,ask,fm;cbn [fst snd];rewrite fact_subst;reflexivity. Qed.
Local Ltac smaller:=first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound].
Local Ltac child G z I C ix b:=let c:=constr:(C ix _ _ eq_refl) in lazymatch type of c with derives _ (fact _ _ _ ?xs)=>
 let ys:=eval cbn [snd fst CostProgram.wt CostProgram.fm CostProgram.children] in xs in let y:=fresh in pose proof(here_prior G false false target z _ b ys I eq_refl ltac:(smaller) c) as y;rewrite at_fields in y;exact y end.
Lemma branches:cases false false (globals false Var) target.
Proof. intros t i inc;destruct t,i;cbn [group In] in inc;try solve[exfalso;intuition discriminate];intros G z M C P I;
 rewrite global_sub in M;cbn [head_at output wt snd];rewrite at_fields.
 - exact(write G (z 0)(z 1) ground Var M tt (budget _ _ _ true _ _ _ _ P)).
 - exact(C 0 _ _ eq_refl).
 - eapply(write _ _ _ arrow (regs[Var 0;Var 1;Var 3;Var 4]) M);[split;[exact(C 0 _ _ eq_refl)|split;[child G z I C 1 true|exact tt]]|exact(budget _ _ _ true _ _ _ _ P)].
 - exact(C 0 _ _ eq_refl).
 - exact(write G (z 0)(z 1) empty Var M tt (budget _ _ _ false _ _ _ _ P)).
 - eapply(write _ _ _ cons (regs[Var 0;Var 1;Var 4;Var 5]) M);[split;[child G z I C 0 true|split;[child G z I C 1 false|exact tt]]|exact(budget _ _ _ false _ _ _ _ P)].
Qed.
Theorem project G U K b q d p k (M:derives G(CostProgram.model U K))(P:derives G(ask K U(wt b q d p k))):
 derives G(ask K U(fm b q p)).
Proof. pose proof(RowInduction.run false false (globals false Var) target ltac:(intro;apply fact_bounded) branches
 G (params U K) b [q;d;p;k] eq_refl M ltac:(rewrite global_sub;exact M) P) as F;rewrite at_fields in F;exact F. Qed.
Lemma put G V K b q d p k i a (hd:output i a=wt b q d p k)(Q:raw_fit G V q)(D:raw_fit G V d)
 (M:derives G(assume V K))(C:facts G(width V)K(children i a)):derives G(ask K(width V)(wt b q d p k)).
Proof.
 pose proof(valid _ _ _ _ _ M C) as F;rewrite hd in F.
 assert(B:derives G(funded b q d p k)) by (destruct b;exact F).
 rewrite <-hd;eapply write;[exact M|exact C|rewrite hd;apply room;[cbn;lia|]].
 intros z I. pose proof(head_small _ _ _ _ _ Q (and_left _ _ _ B)) as pm.
 destruct (Construct.term_eq_dec z q) as [->|N];[apply input_small,Q|].
 destruct (Construct.term_eq_dec z d) as [->|N'];[apply input_small,D|].
 destruct (Construct.term_eq_dec z p) as [->|N''];[exact pm|].
 assert (z=k) by (cbn in I;intuition congruence);subst;exact(weight_small _ _ _ _ _ _ _ Q D B).
Qed.
Print Assumptions project.
