(** Open the bounded selection once. All subsequent prefix comparisons and
    physical checks in the continuation refer to the identical tuple. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelSelection Require Search.
From ModelChoice Require Import Rows Choice Selected.
From ModelChoice Require Virtual Moves.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).

Lemma visit P k : forall n G s (b:term n) past Z,
 derives G(run(chain P k s)b past) ->
 (forall m J (r:Fin n->Fin m), Moves.include G J r -> forall xs,
 length xs=k -> derives J(selected P s (trename r b)(map(trename r)past)xs) ->
 derives J(frename r Z)) -> derives G Z.
Proof.
 induction k as [|k ih];intros n G s b past Z block use.
 - pose(r:=fun i:Fin n=>i).
   assert(inc:Moves.include G G r) by (intros A ha;rewrite Moves.form_id by reflexivity;exact ha).
   pose proof(use n G r inc [] eq_refl)as out.
   rewrite Moves.form_id in out by reflexivity;apply out.
   rewrite Moves.term_id by reflexivity.
   replace (map(trename r)past) with past;[exact block|].
   clear block use out;induction past;cbn;[reflexivity|f_equal;auto;symmetry;apply Moves.term_id;reflexivity].
 - eapply existential_elim;[exact block|].
   pose(A:=completion P k). pose(B:=chain P k Search.least).
   pose(v:=@variable (S n) fzero).
   pose(head:=best s A (lift b)(map lift past)v).
   pose(cell:=conjunction head (run B (lift b)(stack past))).
   pose(K:=cell::map(frename fsucc)G).
   change(derives K(frename fsucc Z)).
   apply(ih _ K Search.least (lift b)(stack past)(frename fsucc Z) (rhs(here_rule _ cell))).
   intros m J r moved xs size tail.
   pose(f:=fun i=>r(fsucc i)).
   assert(inc:Moves.include G J f).
   { intros a ha;rewrite <- (Moves.form_comp a _ _ fsucc r f) by reflexivity.
     apply moved;right;now apply in_map. }
   rewrite (Moves.form_comp Z _ _ fsucc r f) by reflexivity.
   apply(use m J f inc (trename r v::xs));[cbn;now rewrite size|].
   assert(bm:trename r(lift b)=trename f b) by (apply Moves.term_comp;reflexivity).
   assert(pm:map(trename r)(map lift past)=map(trename f)past).
   { rewrite map_map;apply map_ext;intro t;apply Moves.term_comp;reflexivity. }
   apply conjunction_intro.
   + rewrite size;pose proof(lhs(hypothesis _ _ _ (moved cell (or_introl eq_refl))))as top.
     change(derives J(frename r (best s A (lift b)(map lift past)v))) in top.
     now rewrite best_ren,bm,pm in top.
   + unfold stack in tail;cbn [map] in tail;now rewrite bm,pm in tail.
Qed.

Record report {n} (G:list(formula n)) P k (b:term n) (xs:list(term n)) := {
 arity : length xs=S k;
 chosen : derives G(winner P b xs);
 checker : derives G(fm(registers xs)P);
 bounds : forall t, In t xs -> derives G(less_equal t b);
 threshold : forall i ys, length ys=k -> derives G(fm(names(ground_env(i::ys)))P) ->
   derives G(less_equal(numeral i)(registers xs 0))
}.
Theorem read {n} G P k (b:term n) Z (st:derives G(Virtual.stop(law P(S k))b))
 (block:derives G(run(chain P(S k) Search.greatest)b []))
 (use:forall m J (r:Fin n->Fin m), Moves.include G J r -> forall xs,
   report J P k (trename r b) xs -> derives J(frename r Z)) : derives G Z.
Proof.
 apply(visit P (S k) n G Search.greatest b [] Z block).
 intros m J r inc xs size win;apply(use m J r inc xs).
 refine {|arity:=size;chosen:=win;checker:=actual J _ _ _ win;bounds:=fits J _ _ _ _ _ win|}.
 intros i ys count seed;destruct xs as [|x tail];[discriminate|].
 injection size as size;change(derives J(less_equal(numeral i)x)).
 apply(dominate J P _ x tail i ys win);[lia| |exact seed].
 rewrite size,<-Virtual.stop_ren;apply(Moves.proof _ _ st _ _ _ inc).
Qed.
Theorem from_numerals {n} G P (b:term n) i ys Z
 (st:derives G(Virtual.stop(law P(S(length ys)))b))
 (seed:derives G(fm(names(ground_env(i::ys)))P))
 (use:forall m J (r:Fin n->Fin m), Moves.include G J r -> forall xs,
   report J P (length ys)(trename r b)xs -> derives J(frename r Z)) : derives G Z.
Proof. exact(read G P _ b Z st (Selected.at_stop G P b (i::ys) st seed) use). Qed.
Theorem independent {n} G P k (b c:term n) xs ys
 (bs:derives G(Virtual.stop(law P(S k))b))
 (cs:derives G(Virtual.stop(law P(S k))c))
 (left:report G P k b xs) (right:report G P k c ys) :
 forall i, derives G(equal(registers xs i)(registers ys i)).
Proof.
 pose(F:=winner P (variable fzero)(map lift ys)).
 assert(opened:forall t:term n,instantiate F t=winner P t ys).
 { intro t;unfold instantiate,F,winner;now rewrite selected_sub,unlift. }
 assert(other:derives G(winner P b ys)).
 { rewrite <-opened;eapply equality_replace;[exact(Virtual.unique _ G c b cs bs)|].
   rewrite opened;exact(chosen _ _ _ _ _ right). }
 apply(unique_at G P Search.greatest b (lhs(lhs bs)) [] xs ys);
 [rewrite (arity _ _ _ _ _ left),(arity _ _ _ _ _ right);reflexivity|exact(chosen _ _ _ _ _ left)|exact other].
Qed.
Print Assumptions visit.
Print Assumptions from_numerals.
Print Assumptions independent.
