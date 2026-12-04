(** Bounded lexicographic choice with the prefix as greatest coordinate
    and least witnesses at all later coordinates. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Selector.
From UniformTarget Require Cut.
From UniformReadback Require Boundary.
From ModelSelection Require Search.
From ModelChoice Require Import Rows.
From ModelChoice Require Virtual.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation fresh := (variable fzero).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Definition best s (A:query) {n} (b:term n) xs x :=
 conjunction (less_equal x b) (conjunction (run A b (x::xs))
 (universal (implication (less_equal fresh (lift b))
  (implication (next A b xs) (Search.order s fresh (lift x)))))).
Lemma as_guard s (A:query) {n} (b x:term n) xs :
 best s A b xs x = Search.guard s (next A b xs) b x.
Proof. unfold best,Search.guard;rewrite next_at;reflexivity. Qed.
Lemma best_sub s A {n m} (f:Fin n->term m) b xs x :
 fsubst f (best s A b xs x)=best s A (tsubst f b)(map(tsubst f)xs)(tsubst f x).
Proof. destruct s;unfold best,next,Search.order;cbn [fsubst tsubst];
 rewrite !run_sub,!lift_tm,stack_sub;reflexivity. Qed.
Lemma best_ren s A {n m} (f:Fin n->Fin m) b xs x :
 frename f (best s A b xs x)=best s A (trename f b)(map(trename f)xs)(trename f x).
Proof. destruct s;unfold best,next,Search.order;cbn [frename trename];
 rewrite !run_ren,!Cut.lift_rename,stack_ren;reflexivity. Qed.
Definition choose (s:Search.side) (A B:query) : query.
Proof.
 refine {|run:=fun n b xs => existential(conjunction
   (best s A (lift b)(map lift xs) fresh) (run B (lift b)(stack xs)))|}.
 - intros;cbn [fsubst];rewrite best_sub,run_sub,lift_tm,stack_sub,!map_map.
   f_equal;f_equal;f_equal;apply map_ext;apply lift_tm.
 - intros;cbn [frename];rewrite best_ren,run_ren,Cut.lift_rename,stack_ren,!map_map.
   f_equal;f_equal;f_equal;apply map_ext;apply Cut.lift_rename.
Defined.
Fixpoint chain (P:stmt) (k:nat) (s:Search.side) : query := match k with
 | 0=>physical P
 | S j=>choose s (completion P j) (chain P j Search.least)
 end.
Definition law (P:stmt) (k:nat) : Virtual.condition.
Proof.
 refine {|Virtual.test:=fun n b=>implication(run(completion P k)b [])(run(chain P k Search.greatest)b [])|};
 intros;cbn [fsubst frename];now rewrite ?run_sub,?run_ren.
Defined.
Lemma put_choose {n} G s A B (b x:term n) xs :
 derives G(best s A b xs x) -> derives G(run B b(x::xs)) -> derives G(run(choose s A B)b xs).
Proof.
 intros a b'. apply(existential_intro _ _ _ x);unfold instantiate;cbn [fsubst];
 rewrite best_sub,run_sub,unpack,instance_shift_term,map_map.
 replace (map (fun x0:term n=>tsubst(fin_match x variable)(lift x0))xs) with xs.
 - exact(conjunction_intro _ _ _ _ a b').
 - clear a b'; induction xs;cbn;[reflexivity|now rewrite instance_shift_term,<-IHxs].
Qed.
Lemma body_best s A {n} (b:term n) xs :
 Search.body s (next A b xs) b = best s A (lift b)(map lift xs) fresh.
Proof. unfold Search.body,best,next,SearchBounded.all_bounded.
 rewrite run_ren,Cut.lift_rename,stack_ren;reflexivity. Qed.
Lemma choose_standard P k : forall n G s m (xs:list(term n)),
 derives G(run(completion P k)(numeral m)xs) -> derives G(run(chain P k s)(numeral m)xs).
Proof.
 induction k as [|k ih];intros n G s m xs ok;[exact ok|].
 pose(A:=completion P k). pose(b:=@numeral n m).
 pose proof(Search.from_some G s (next A b xs) m ok)as selected.
 eapply existential_elim;[exact selected|].
 match goal with |- derives ?J _ => change(derives J (frename fsucc (run(choose s A (chain P k Search.least)) b xs))) end.
 rewrite run_ren. apply(put_choose _ _ _ _ _ fresh).
 - rewrite <-body_best;apply here_rule.
 - unfold b;rewrite rename_numeral. apply ih.
   change(derives (Search.body s (next A b xs) b :: map (frename fsucc) G)
     (run A (numeral m) (stack xs))).
   rewrite body_best. unfold b;rewrite rename_numeral. exact(lhs(rhs(here_rule _ _))).
Qed.
Theorem standard P k : Virtual.standard (law P k).
Proof. intros n G m;apply implication_intro,choose_standard,here_rule. Qed.
Theorem at_stop {n} G P k (b:term n) (stop:derives G(Virtual.stop(law P k)b))
 (seed:derives G(run(completion P k)b [])) : derives G(run(chain P k Search.greatest)b []).
Proof. exact(mp (Virtual.local _ G b (lhs stop)) seed). Qed.
Theorem compare {n} G s A (b x y:term n) xs (chosen:derives G(best s A b xs x))
 (fit:derives G(less_equal y b)) (ok:derives G(run A b(y::xs))) :
 derives G(Search.order s y x).
Proof. rewrite as_guard in chosen;apply(Search.at_candidate _ _ _ _ _ _ chosen fit);now rewrite next_at. Qed.
Theorem unique_field {n} G s A (b x y:term n) xs (old:derives G(Selector.good b))
 (win:derives G(best s A b xs x)) (other:derives G(best s A b xs y)) : derives G(equal x y).
Proof.
 pose proof(compare G s A b x y xs win (lhs other)(lhs(rhs other)))as yx.
 pose proof(compare G s A b y x xs other (lhs win)(lhs(rhs win)))as xy.
 apply(Boundary.antisymmetric G y x (Cut.down G b y old (lhs other)));destruct s;assumption.
Qed.
Print Assumptions standard.
Print Assumptions at_stop.
Print Assumptions unique_field.
