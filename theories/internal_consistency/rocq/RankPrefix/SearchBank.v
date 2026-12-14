(** Bounded scalar minimization for a finite library of arithmetic predicates.
    Every instance decides between absence and a minimum. Its two external
    parameters have no bound, even in the proof for a numeral interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require StandardCapacity.
From RankSep Require Logic Edges.
From ModelSelection Require Search SearchBounded.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'zv'" := (variable fzero).
Local Notation "'sh' t" := (trename fsucc t) (at level 10).

Definition args3 {X} (x a b base:X)i:=match i with 0=>x|1=>a|2=>b|_=>base end.
Definition at3 {n} P (x a b:term n):=Logic.read Edges.window(args3 x a b zero)P.
Lemma sub3 {m n} (s:Fin m->term n) P x a b:
 fsubst s(at3 P x a b)=at3 P(tsubst s x)(tsubst s a)(tsubst s b).
Proof. apply Logic.natural;intros [|[|[|j]]];reflexivity. Qed.
Lemma ren3 {m n} (s:Fin m->Fin n) P x a b:
 frename s(at3 P x a b)=at3 P(trename s x)(trename s a)(trename s b).
Proof. apply Logic.raised;intros [|[|[|j]]];reflexivity. Qed.
Definition test {n} P (a b:term n):=at3 P zv (sh a)(sh b).
Definition minimum {n} P (a b t:term n):=
 existential(conjunction(less_equal zv(sh t))(conjunction(test P a b)
 (universal(implication(less_equal zv(sh(sh t)))(implication(test P(sh a)(sh b))(less_equal(sh zv)zv)))))).
Definition empty_at {n} P (a b t:term n):=universal(implication(less_equal zv(sh t))(neg(test P a b))).
Definition choice {n} P (a b t:term n):=disjunction(empty_at P a b t)(minimum P a b t).
Lemma crossed {n}(a:term n):trename(Syntax.weak fsucc)(sh a)=sh(sh a).
Proof. induction a;cbn;congruence. Qed.
Lemma search_form {n} P (a b t:term n): minimum P a b t=Search.found Search.least(test P a b)t.
Proof. unfold minimum,Search.found,Search.body,SearchBounded.all_bounded,Search.order,test;now rewrite ren3,!crossed. Qed.
Lemma numeral_choice {n} G P (a b:term n) k:derives G(choice P a b(numeral k)).
Proof. unfold choice;rewrite search_form;apply Search.standard. Qed.
Definition local {n} P (c:term n):=universal(universal(universal(implication(less_equal zv(sh(sh(sh c))))
 (choice P (sh(sh zv))(sh zv)zv)))).
Lemma choice_sub {m n} (s:Fin m->term n) P a b t:
 fsubst s(choice P a b t)=choice P(tsubst s a)(tsubst s b)(tsubst s t).
Proof. unfold choice,empty_at,minimum,test,neg;cbn [fsubst tsubst fin_match lift_sub];now rewrite !sub3,!lift_tm. Qed.
Lemma local_sub {m n} (s:Fin m->term n) P c:fsubst s(local P c)=local P(tsubst s c).
Proof. unfold local;cbn [fsubst tsubst fin_match lift_sub];now rewrite choice_sub,!lift_tm. Qed.
Lemma local_ground {n} G P k:@derives n G(local P(numeral k)).
Proof. apply universal_intro,universal_intro.
 unfold local;rewrite !rename_numeral.
 pose(pr:=@SearchBounded.standard (S(S n)) (map(frename fsucc)(map(frename fsucc)G)) (choice P (sh(sh zv))(sh zv)zv) k);unfold SearchBounded.all_bounded in pr;rewrite rename_numeral in pr;apply pr.
 intros j fit;unfold instantiate;rewrite choice_sub;apply numeral_choice.
Qed.
Lemma choose {n} G P (c a b t:term n)(h:derives G(local P c))(fit:derives G(less_equal t c)):
 derives G(choice P a b t).
Proof.
 pose proof(universal_elim _ _ _ a h)as A;unfold instantiate in A;cbn [fsubst tsubst fin_match lift_sub] in A;
 rewrite choice_sub,!lift_tm,!instance_shift_term in A.
 pose proof(universal_elim _ _ _ b A)as B;unfold instantiate in B;cbn [fsubst tsubst fin_match lift_sub] in B;
 rewrite choice_sub,!lift_tm,!instance_shift_term in B.
 pose proof(universal_elim _ _ _ t B)as T;unfold instantiate in T;cbn [fsubst tsubst fin_match]in T;
 rewrite choice_sub,!instance_shift_term in T;exact(implication_elim _ _ _ _ T fit).
Qed.
Fixpoint library {n}(ps:list Logic.form)(c:term n):formula n:=match ps with
| []=>equal zero zero|p::qs=>conjunction(local p c)(library qs c)end.
Lemma library_sub {m n} (s:Fin m->term n) ps c:
 fsubst s(library ps c)=library ps(tsubst s c).
Proof. induction ps;cbn [library fsubst];[reflexivity|now rewrite local_sub,IHps]. Qed.
Lemma library_ground {n} G ps k:@derives n G(library ps(numeral k)).
Proof. induction ps;[apply equality_refl|apply conjunction_intro;[apply local_ground|assumption]]. Qed.
Lemma lookup {n} G ps P (c:term n)(key:In P ps)(h:derives G(library ps c)):derives G(local P c).
Proof. induction ps;[contradiction|destruct key as[<-|key];[exact(conjunction_left _ _ _ _ h)|apply IHps;[exact key|exact(conjunction_right _ _ _ _ h)]]]. Qed.
Print Assumptions library_ground.
Print Assumptions choose.
