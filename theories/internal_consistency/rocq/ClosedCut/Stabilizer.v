(** The right stabilizer of a definable unary predicate by addition or multiplication. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Laws.
Import ListNotations FirstOrder FunctionalSyntax.
Definition op {n} (mult:bool) (x y:term n) := if mult then multiplication x y else addition x y.
Definition base (L:Virtual.condition) : Virtual.condition.
Proof. refine {|Virtual.test:=fun n x=>Laws.mem L x|};[apply Virtual.good_sub|apply Virtual.good_ren]. Defined.
Definition stable (mult:bool) (P:Virtual.condition) : Virtual.condition.
Proof.
 refine {|Virtual.test:=fun n x=>conjunction(Virtual.test P x)
    (universal(implication(Virtual.test P(variable fzero))
          (Virtual.test P(op mult (variable fzero)(trename fsucc x)))))|}.
 - intros;destruct mult;cbn [fsubst];rewrite !Virtual.test_sub;cbn [op tsubst lift_sub fin_match];
   now rewrite lift_tm.
 - intros;destruct mult;cbn [frename];rewrite !Virtual.test_ren;cbn [op trename weak fin_match];
   now rewrite Cut.lift_rename.
Defined.
Definition additive L := stable false (base L).
Definition carrier L := stable true (additive L).
Local Abbreviation atp := Virtual.test.
Lemma original mult P {n} G (x:term n) : derives G(atp(stable mult P)x)->derives G(atp P x).
Proof. apply conjunction_left. Qed.
Lemma act mult P {n} G (t x:term n) (p:derives G(atp(stable mult P)x))
 (q:derives G(atp P t)) : derives G(atp P(op mult t x)).
Proof.
 pose proof(universal_elim _ _ _ t (conjunction_right _ _ _ _ p))as law.
 unfold instantiate in law;cbn [fsubst] in law;rewrite !Virtual.test_sub in law.
 destruct mult;cbn [op tsubst fin_match] in *;rewrite instance_shift_term in law;
 exact(implication_elim _ _ _ _ law q).
Qed.
Lemma build mult P {n} G (x:term n) (p:derives G(atp P x))
 (action:forall m J (r:Fin n->Fin m),Moves.include G J r->forall t,
   derives J(atp P t)->derives J(atp P(op mult t(trename r x)))) :
 derives G(atp(stable mult P)x).
Proof.
 apply conjunction_intro;[exact p|]. apply universal_intro,implication_intro.
 apply action;[intros F inG;right;now apply in_map|apply here_rule].
Qed.
Lemma move P {n} G (x:term n) m J (r:Fin n->Fin m) (inc:Moves.include G J r)
 (p:derives G(atp P x)) : derives J(atp P(trename r x)).
Proof. rewrite <-Virtual.test_ren;exact(Moves.proof _ _ p _ _ _ inc). Qed.
Lemma change_at P {n} G (x y:term n) (eqn:derives G(equal x y))
 (p:derives G(atp P x)) : derives G(atp P y).
Proof.
 assert(I:forall t:term n,instantiate(atp P(variable fzero))t=atp P t).
 { intros;unfold instantiate;now rewrite Virtual.test_sub. }
 rewrite <-I;eapply equality_replace;[exact eqn|now rewrite I].
Qed.
Lemma closed_move L {n} G m J (r:Fin n->Fin m)(inc:Moves.include G J r)
 (cl:@derives n G(Virtual.closed (Laws.extend L))) : derives J(Virtual.closed (Laws.extend L)).
Proof. rewrite <- (Virtual.closed_ren (Laws.extend L) r);exact(Moves.proof _ _ cl _ _ _ inc). Qed.
Lemma advance L {n} G (x:term n) (cl:derives G(Virtual.closed (Laws.extend L)))
 (q:derives G(atp(base L)x)) : derives G(atp(base L)(successor x)).
Proof.
 pose proof(universal_elim _ _ _ x cl)as h;unfold instantiate in h;cbn [fsubst] in h.
 rewrite !Virtual.good_sub in h;exact(implication_elim _ _ _ _ h q).
Qed.
Lemma zero_at L {n} G (seeds:Virtual.standard L) : @derives n G(atp(base L)zero).
Proof. exact(Virtual.all_standard _ (Laws.standard _ seeds) n G 0). Qed.
