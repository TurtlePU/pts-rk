(** Following a successor de Bruijn index peels one actual tail in R. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Laws Carrier Pair.
From ClosedGen Require Import Physical.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation tr := (trename fsucc).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).
Fixpoint slot i {n}(s v:term n):formula n :=match i with
 |0=>Pair.projection true s v
 |S j=>existential(conjunction(Pair.projection false(tr s)v0)(slot j v0(tr v)))end.
Lemma projection_sub {n m}(f:Fin n->term m)b s x :
 fsubst f(Pair.projection b s x)=Pair.projection b(tsubst f s)(tsubst f x).
Proof. destruct b;unfold Pair.projection,Pair.graph,Pair.cons;cbn [fsubst tsubst lift_sub fin_match];now rewrite !lift_tm. Qed.
Lemma slot_sub i {n m}(f:Fin n->term m)s y:
 fsubst f(slot i s y)=slot i(tsubst f s)(tsubst f y).
Proof. revert n m f s y;induction i;intros;cbn [slot fsubst];rewrite projection_sub;[reflexivity|now rewrite IHi,!lift_tm]. Qed.
Lemma slot_ren i {n m}(r:Fin n->Fin m)s y:
 frename r(slot i s y)=slot i(trename r s)(trename r y).
Proof.
 assert(P:forall n m (g:Fin n->Fin m)b t x,
 frename g(Pair.projection b t x)=Pair.projection b(trename g t)(trename g x))
 by(intros;destruct b;unfold Pair.projection,Pair.graph,Pair.cons;cbn [frename trename weak fin_match];now rewrite !Cut.lift_rename).
 revert n m r s y;induction i;intros;cbn [slot frename];rewrite P;[reflexivity|now rewrite IHi,!Cut.lift_rename].
Qed.
Definition shifted {n} i (x s v:term n):=match i with O=>equal v x|S j=>slot j s v end.
Lemma change_word i {n} G (s t v:term n)(eqn:derives G(equal s t)):
 derives G(slot i s v)->derives G(slot i t v).
Proof.
 assert(inst:forall u,instantiate(slot i v0(tr v))u=slot i u v)
 by(intro;unfold instantiate;rewrite slot_sub,instance_shift_term;reflexivity).
 intro a;rewrite <-inst;eapply equality_replace;[exact eqn|now rewrite inst].
Qed.
Theorem update L {n} G (x s v:term n) i (cl:derives G(Virtual.closed(Laws.extend L)))
 (X:derives G(guard L x))(S':derives G(guard L s)):
 derives G(iff(slot i(cons x s)v)(shifted i x s v)).
Proof.
 destruct i as[|i];[exact(Pair.read L true G x s v cl X S')|].
 cbn [slot shifted];apply conjunction_intro;apply implication_intro.
 - eapply existential_elim;[apply here_rule|].
   match goal with |- derives ?J _ => assert(inc:Moves.include G J fsucc)by(intros A ha;right;right;now apply in_map) end.
   pose proof(Pair.read L false _ (tr x)(tr s)v0
    (Stabilizer.closed_move _ _ _ _ _ inc cl)
    (Stabilizer.move _ _ _ _ _ _ inc X)(Stabilizer.move _ _ _ _ _ _ inc S'))as tail.
   rewrite slot_ren;eapply change_word;[exact(mp(lhs tail)(lhs(here_rule _ _)))|exact(rhs(here_rule _ _))].
 - apply(existential_intro _ _ _ s);unfold instantiate;cbn [fsubst];rewrite projection_sub,slot_sub,!instance_shift_term.
   apply conjunction_intro;[apply under;exact(Pair.project false _ _ _ _ (Pair.written L _ _ _ X S'))|apply here_rule].
Qed.
Print Assumptions update.
