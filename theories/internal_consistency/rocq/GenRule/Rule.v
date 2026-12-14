(** Object-R validity at all physical assignments of a given live depth.
    The parameter bank stays fixed when the assignment gains a field. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Syntax Theories.
From Robinson Require Import FiniteFold.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped Laws Stabilizer Pair.
From ClosedGen Require Physical Meaning.
From GenRule Require Binder Environment.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation fresh := (variable fzero).
Definition valid L I {n} (bank:nat->term n) d p :=
 universal(implication(Environment.word L d fresh)(Binder.sat L I(Meaning.raised bank)fresh p)).

Lemma variable_terms {n m} (r:Fin n->Fin m)(f:Fin n->term m)
 (same:forall i,f i=variable(r i)) t : tsubst f t=trename r t.
Proof. induction t;cbn;congruence. Qed.
Lemma variable_formulas {n} (p:formula n) : forall m (r:Fin n->Fin m)(f:Fin n->term m),
 (forall i,f i=variable(r i)) -> fsubst f p=frename r p.
Proof. induction p;intros m r f same;cbn;f_equal;try apply variable_terms;
 try apply IHp1;try apply IHp2;try exact same.
 all: apply IHp;intro i;dependent elimination i;cbn [weak lift_sub fin_match];[reflexivity|now rewrite same].
Qed.

Lemma sat_ren L I p {n m} b c w (r:Fin n->Fin m) (bc:forall i,trename r(b i)=c i):
 frename r(Binder.sat L I b w p)=Binder.sat L I c(trename r w)p.
Proof.
 pose(f:=fun i=>variable(r i)).
 rewrite <-(variable_formulas _ _ r f (fun _=>eq_refl)).
 rewrite Binder.sat_sub with(c:=c).
 - now rewrite (variable_terms r f (fun _=>eq_refl)).
 - intro i;now rewrite (variable_terms r f (fun _=>eq_refl)).
Qed.
Lemma valid_ren L I {n m} (r:Fin n->Fin m) b c d p (bc:forall i,trename r(b i)=c i):
 frename r(valid L I b d p)=valid L I c d p.
Proof.
 unfold valid;cbn [frename];rewrite Environment.word_ren,sat_ren with(c:=Meaning.raised c).
 - reflexivity.
 - exact(Meaning.raised_ren r b c bc).
Qed.
Lemma use_at L I {n} G (bank:nat->term n) d w p
 (proof:derives G(valid L I bank d p))(word:derives G(Environment.word L d w)):
 derives G(Binder.sat L I bank w p).
Proof.
 pose proof(universal_elim _ _ _ w proof)as h.
 unfold instantiate in h;cbn [fsubst] in h.
 rewrite Environment.word_sub,Binder.sat_sub with(c:=bank) in h by (intro;apply instance_shift_term).
 exact(implication_elim _ _ _ _ h word).
Qed.

Theorem generalize L I {n} G (bank:nat->term n) d p
 (cl:derives G(Virtual.closed(Laws.extend L))) :
 derives G(implication(valid L I bank(S d)p)(valid L I bank d(H.All p))).
Proof.
 apply implication_intro.
 set (ctx:=valid L I bank(S d)p::G).
 assert (prem:derives ctx(valid L I bank(S d)p)) by apply here_rule.
 assert (initial:derives ctx(Virtual.closed(Laws.extend L))) by (apply under;exact cl).
 apply universal_intro,implication_intro.
 set (ctx1:=Environment.word L d fresh::map(frename fsucc)ctx).
 assert (inc:Moves.include ctx ctx1 fsucc) by (intros A ha;right;now apply in_map).
 pose proof(Stabilizer.closed_move _ _ _ _ _ inc initial)as cl1.
 assert (old:derives ctx1(Environment.word L d fresh)) by apply here_rule.
 pose proof(Binder.commute L I p ctx1 (Meaning.raised bank) fresh cl1
   (conjunction_left _ _ _ _ old))as equation.
 eapply implication_elim;[exact(conjunction_right _ _ _ _ equation)|].
 apply universal_intro,implication_intro.
 set (ctx2:=Physical.guard L fresh::map(frename fsucc)ctx1).
 assert (inc2:Moves.include ctx1 ctx2 fsucc) by (intros A ha;right;now apply in_map).
 pose proof(Moves.proof _ _ prem _ _ _ inc)as h1.
 rewrite valid_ren with(c:=Meaning.raised bank) in h1 by reflexivity.
 pose proof(Moves.proof _ _ h1 _ _ _ inc2)as h2.
 rewrite valid_ren with(c:=Meaning.raised(Meaning.raised bank)) in h2 by reflexivity.
 apply(use_at L I ctx2 _ (S d) _ p h2).
 apply Environment.push;[exact(Stabilizer.closed_move _ _ _ _ _ inc2 cl1)|apply here_rule|].
 pose proof(Moves.proof _ _ old _ _ _ inc2)as moved;now rewrite Environment.word_ren in moved.
Qed.

Theorem from_line L I {n} G (bank:nat->term n) d prev i claim
 (cl:derives G(Virtual.closed(Laws.extend L)))
 (ok:Hilbert.check_line (Theories.axiom_formula Theories.THFinite) prev
      (Hilbert.Line claim (Hilbert.Gen i))=true)
 (previous:forall p, nth_error prev i=Some p -> derives G(valid L I bank(S d)p)):
 derives G(valid L I bank d claim).
Proof.
 cbn [Hilbert.check_line Hilbert.reason Hilbert.claim] in ok.
 destruct (nth_error prev i)as[p|]eqn:row;[|discriminate].
 apply H.formula_eqb_eq in ok;subst claim.
 exact(implication_elim _ _ _ _ (generalize L I G bank d p cl)(previous p eq_refl)).
Qed.
Print Assumptions generalize.
Print Assumptions from_line.
