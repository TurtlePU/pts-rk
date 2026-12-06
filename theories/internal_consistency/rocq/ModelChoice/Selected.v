(** The fully instantiated model choice, in the physical register order. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Selector.
From ModelSelection Require Search.
From ModelChoice Require Import Rows Choice.
From ModelChoice Require Virtual.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).

Fixpoint selected {n} P s (b:term n) past (xs:list(term n)) : formula n :=
 match xs with
 | [] => run(physical P)b past
 | x::tail => conjunction (best s(completion P(length tail))b past x)
             (selected P Search.least b(x::past)tail)
 end.
Definition winner {n} P (b:term n) xs := selected P Search.greatest b [] xs.
Lemma selected_sub {n m} (f:Fin n->term m) P s b past xs :
 fsubst f (selected P s b past xs)=selected P s (tsubst f b)(map(tsubst f)past)(map(tsubst f)xs).
Proof. revert s past;induction xs;intros;cbn [selected map fsubst];[apply run_sub|].
 rewrite best_sub,IHxs,length_map;reflexivity. Qed.
Lemma selected_ren {n m} (f:Fin n->Fin m) P s b past xs :
 frename f (selected P s b past xs)=selected P s (trename f b)(map(trename f)past)(map(trename f)xs).
Proof. revert s past;induction xs;intros;cbn [selected map frename];[apply run_ren|].
 rewrite best_ren,IHxs,length_map;reflexivity. Qed.
Lemma unlift {n} (x:term n) xs :
 map (tsubst(fin_match x variable))(map lift xs)=xs.
Proof. exact (f_equal (@tl _) (unpack x xs)). Qed.
Lemma change_head {n} G P s (b x y:term n) past xs
 (eqn:derives G(equal x y))(win:derives G(selected P s b(x::past)xs)):
 derives G(selected P s b(y::past)xs).
Proof.
 pose(F:=selected P s (lift b)(stack past)(map lift xs)).
 assert(I:forall z:term n,instantiate F z=selected P s b(z::past)xs).
 { intro z;unfold instantiate,F;now rewrite selected_sub,instance_shift_term,unpack,unlift. }
 rewrite <-I;eapply equality_replace;[exact eqn|now rewrite I].
Qed.
Theorem unique_at {n} G P s (b:term n) (old:derives G(Selector.good b)) past xs ys
 (size:length xs=length ys)(left:derives G(selected P s b past xs))
 (right:derives G(selected P s b past ys)) : forall i,
 derives G(equal(nth i xs zero)(nth i ys zero)).
Proof.
 revert s past ys size left right. induction xs as [|x xs ih];intros s past [|y ys] size left right;
 try discriminate;intros i.
 - destruct i;apply equality_refl.
 - injection size as size.
   assert(head:derives G(equal x y)).
   { apply (unique_field G s (completion P(length xs))b x y past old (lhs left)).
     rewrite size;exact(lhs right). }
   destruct i;[exact head|].
   exact(ih Search.least (y::past) ys size
      (change_head G P _ b x y past xs head (rhs left)) (rhs right) i).
Qed.
Theorem certificate {n} G P s (b:term n) past xs (win:derives G(selected P s b past xs)) :
 derives G(run(physical P)b(rev xs++past)).
Proof. revert s past win;induction xs;intros;[exact win|].
 cbn [rev];rewrite <-app_assoc;exact(IHxs _ _ (rhs win)). Qed.
Definition registers {n} (xs:list(term n)) i := nth i xs zero.
Theorem actual {n} G P (b:term n) xs (win:derives G(winner P b xs)) :
 derives G(fm(registers xs)P).
Proof. pose proof(certificate G _ _ _ _ _ win)as C.
 unfold physical,run,slot in C;now rewrite app_nil_r,rev_involutive in C. Qed.
Theorem fits {n} G P s (b:term n) past xs (win:derives G(selected P s b past xs)) :
 forall t,In t xs -> derives G(less_equal t b).
Proof. revert s past win;induction xs;intros s past win t hit;[contradiction|].
 destruct hit as [<-|inside];[exact(lhs(lhs win))|exact(IHxs _ _ (rhs win)t inside)]. Qed.
Definition ground_env (xs:list nat) i := nth i xs 0.
Lemma ground_slot {n} (ys:list nat) i : nth i (map (@numeral n) ys) zero=numeral(nth i ys 0).
Proof. revert i;induction ys;intros [|i];cbn;auto. Qed.
Lemma numeral_seed {n} G P (b:term n) (ys:list nat)
 (physical_seed:derives G(fm(names(ground_env ys))P))
 (inside:forall i,In i ys -> derives G(less_equal(numeral i)b)) :
 derives G(run(completion P(length ys))b []).
Proof.
 rewrite <- (length_map (@numeral n) ys).
 apply candidate.
 - intros t h;apply in_map_iff in h as [i [<- hi]];now apply inside.
 - unfold physical,run,slot;rewrite app_nil_r,rev_involutive.
   erewrite fm_ext;[exact physical_seed|].
   intro i;apply ground_slot.
Qed.
Theorem at_stop {n} G P (b:term n) ys
 (st:derives G(Virtual.stop(law P(length ys))b))
 (seed:derives G(fm(names(ground_env ys))P)) :
 derives G(run(chain P(length ys) Search.greatest)b []).
Proof.
 apply(Choice.at_stop _ _ _ _ st),numeral_seed;[exact seed|].
 intros i _;exact(Virtual.above_standard _ (Choice.standard _ _) G b i st).
Qed.
Theorem dominate {n} G P (b x:term n) tail i ys
 (win:derives G(winner P b(x::tail))) (size:length ys=length tail)
 (st:derives G(Virtual.stop(law P(S(length tail)))b))
 (seed:derives G(fm(names(ground_env(i::ys)))P)) : derives G(less_equal(numeral i)x).
Proof.
 apply(compare G Search.greatest (completion P(length tail)) b x (numeral i) [] (lhs win));
 [exact(Virtual.above_standard _ (Choice.standard _ _) G b i st)|].
 rewrite <-size,<- (length_map (@numeral n) ys).
 apply candidate.
 - intros t h;apply in_map_iff in h as [j [<- _]];exact(Virtual.above_standard _ (Choice.standard _ _) G b j st).
 - unfold physical,run,slot;rewrite rev_app_distr,rev_involutive.
   erewrite fm_ext;[exact seed|]. intros [|k];[reflexivity|].
   apply ground_slot.
Qed.
Print Assumptions unique_at.
Print Assumptions actual.
Print Assumptions at_stop.
Print Assumptions dominate.
