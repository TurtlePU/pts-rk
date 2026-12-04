(** Decode an arbitrary internal rank witness at a standard input in R.
    Each case split is licensed by an actual bound on a numeral. *)
From Stdlib Require Import List Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From AppendixA Require FiniteCodes.
From Uniform Require Import GroundLogic Selector Capacity StandardLevel.
From UniformLogic Require StandardCapacity.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language Standard Readback CarrierLaw.
Import ListNotations FirstOrder FunctionalSyntax.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Notation "'sh' x" := (trename fsucc x) (at level 10).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).
Local Abbreviation lhs d := (conjunction_left _ _ _ _ d).
Local Abbreviation rhs d := (conjunction_right _ _ _ _ d).
Local Abbreviation tower := FiniteCodes.tower.
Local Abbreviation rank := Readback.rank.
Local Opaque Selector.level.

Lemma level_at_name {n} G (i p:term n) k
 (name:derives G(equal i (num k))) (d:derives G(level i p)) :
 derives G(equal p (num (tower(S k)))).
Proof.
 apply (StandardCapacity.from_level _ k).
 pose (F:=level v0 (sh p)).
 assert (subst:forall t,instantiate F t=level t p).
 { intro t;unfold instantiate,F;rewrite Language.level_sub,instance_shift_term;reflexivity. }
 rewrite <-subst. eapply equality_replace;[exact name|rewrite subst;exact d].
Qed.
Local Definition swap_bound {n} G (i p q:term n) (name:derives G(equal p q))
 (d:derives G(less_equal i p)):derives G(less_equal i q) :=
 replace_name G (Uniform.Language.set Uniform.Language.empty 1 i) 0
  (Uniform.Language.Le (Uniform.Language.V 1) (Uniform.Language.V 0)) p q name d.
Local Definition next_name {n} G (i:term n) k (name:derives G(equal i(num k))):
 derives G(equal (successor i)(num(S k))) :=
 GroundLogic.args G i zero (num k) zero (num(S k)) (fun x _=>successor x)
 (fun x _=>Uniform.Language.Next x) (fun _=>eq_refl) name (equality_refl _ _ _) (equality_refl _ _ _).
Local Ltac twice h := exact (under _ _ _ (under _ _ _ h)).

Lemma interval {n} G x (i lo h:term n)
 (one:derives G(level i lo)) (two:derives G(level(successor i)(successor h)))
 (left:derives G(less_equal lo(num x))) (right:derives G(less_equal(num x) h))
 (cap:derives G(less_equal h(successor h))) : derives G(equal h(num(rank x))).
Proof.
 eapply (bound_cases G x lo);[exact left|intros l small].
 assert (fi:derives (equal lo (num l)::G)(less_equal i(num l))).
 { eapply swap_bound;[apply here_rule|apply under;exact(Capacity.height_fit G _ _ one)]. }
 eapply (bound_cases _ l i);[exact fi|intros j ij].
 pose (D:=equal i(num j)::equal lo(num l)::G).
 assert (lower:derives D(equal lo(num(tower(S j))))) by (eapply (level_at_name D i lo j);[unfold D;apply here_rule|twice one]).
 assert (upper:derives D(equal (successor h)(num(tower(S(S j)))))) by
   (eapply (level_at_name D (successor i) (successor h) (S j));[unfold D;apply next_name,here_rule|twice two]).
 assert (low:derives D(less_equal (num(tower(S j)))(num x))) by
   (eapply StandardCapacity.move_bound;[exact lower|twice left]).
 destruct (le_dec (tower(S j)) x) as [L|L];[|apply source_ex_falso;exact(mp (above_bound _ (tower(S j)) x ltac:(lia)) low)].
 eapply (bound_cases D (tower(S(S j))) h);[eapply swap_bound;[exact upper|twice cap]|intros v smallv].
 assert (high:derives (equal h(num v)::D)(less_equal(num x)(num v))) by
   (eapply swap_bound;[apply here_rule|apply under;twice right]).
 destruct (le_dec x v) as [H|H];[|apply source_ex_falso;exact(mp (above_bound _ x v ltac:(lia)) high)].
 assert (named:derives (equal h(num v)::D)(equal (num(S v))(num(tower(S(S j)))))).
 { eapply StandardCapacity.eq_chain;[apply eq_sym_rule,next_name,here_rule|exact (under _ _ _ upper)]. }
 destruct (Nat.eq_dec (S v) (tower(S(S j)))) as [V|V];
 [|apply source_ex_falso;exact(mp (theory _ _ _ (ax_neq _ _ V)) named)].
 assert (rank x=v) as ->.
 { apply Standard.band_unique with x;[apply Standard.hull_total|exists(S j);lia]. }
 apply here_rule.
Qed.

Lemma decode {n} G x (h:term n) (data:derives G(Graphs.band (num x) h)):
 derives G(equal h(num(rank x))).
Proof.
 pose(F:=fun n (h:term n)=>implication (less_equal h(successor h))(equal h(num(rank x)))).
 assert (up:forall n (t:term n),frename fsucc(F n t)=F (S n)(sh t)) by
   (intros;unfold F;cbn [frename trename];now rewrite rename_numeral).
 eapply implication_elim;[|exact(lhs data)]. change(derives G (F n h)).
 eapply disjunction_elim;[exact(rhs data)| |].
 - apply implication_intro. destruct x as [|x].
   + apply under;exact(rhs(here_rule _ (conjunction (equal zero zero)(equal h zero)))).
   + apply source_ex_falso; eapply implication_elim;[apply (theory _ _ _ (ax_neq (S x) 0 ltac:(lia)))|
     apply under;eapply conjunction_left;apply here_rule].
 - eapply existential_elim;[apply here_rule|rewrite up].
   eapply existential_elim;[apply here_rule|rewrite up].
   apply implication_intro.
   match goal with |-derives (?guard::?B::?ctx) _ =>
     let d:=constr:(under _ _ guard (here_rule ctx B)) in
     pose proof d as info end.
   repeat rewrite rename_numeral in info |- *.
   eapply interval;[exact(lhs info)|exact(lhs(rhs info))|exact(lhs(rhs(rhs info)))|
     exact(rhs(rhs(rhs info)))|apply here_rule].
Qed.

Local Definition limits {n} (x h i lo:term n) :=
 conjunction (level i lo) (conjunction (level(successor i)(successor h))
 (conjunction (less_equal lo x)(less_equal x h))).
Local Definition step {n} (x h i:term n) := existential(limits (sh x)(sh h)(sh i) v0).
Local Lemma limits_sub {m n} (f:Fin m->term n) x h i lo :
 fsubst f (limits x h i lo)=limits (tsubst f x)(tsubst f h)(tsubst f i)(tsubst f lo).
Proof. unfold limits;cbn [fsubst tsubst];now rewrite !Language.level_sub. Qed.
Local Lemma step_sub {m n} (f:Fin m->term n) x h i :
 fsubst f (step x h i)=step (tsubst f x)(tsubst f h)(tsubst f i).
Proof. unfold step;cbn [fsubst];rewrite limits_sub,!Language.L.lift_tm;reflexivity. Qed.
Lemma encode {n} G x h (band:Standard.band x h):@derives n G(Graphs.band (num x)(num h)).
Proof.
 destruct band as [j [[low hi] cap]]. apply conjunction_intro;[exact(numeral_order G h (S h) ltac:(lia))|].
 destruct j as [|j].
 - cbn in low,hi,cap. assert(x=0)as -> by lia;assert(h=0)as -> by lia.
   apply disjunction_left,conjunction_intro;eapply equality_refl.
 - apply disjunction_right.
   change (derives G (existential(step(sh(num x))(sh(num h))v0))).
   apply (existential_intro _ _ _ (num j));unfold instantiate;rewrite step_sub,!instance_shift_term.
   apply (existential_intro _ _ _ (num(tower(S j))));unfold instantiate;rewrite limits_sub,!instance_shift_term.
   apply conjunction_intro;[apply StandardLevel.standard|]. apply conjunction_intro.
   + change (derives G(level(num(S j))(num(S h))));rewrite cap;apply StandardLevel.standard.
   + apply conjunction_intro;apply numeral_order;lia.
Qed.
Lemma only {n} G c x : @derives n G(Graphs.only_band c (num x)(num(rank x))).
Proof.
 apply universal_intro,implication_intro;rewrite !rename_numeral.
 eapply decode;exact(lhs(rhs(here_rule _ _))).
Qed.
Theorem admitted {n} G c x
 (dx:@derives n G(Carrier.domain c (num x))) (dh:derives G(Carrier.domain c (num(rank x)))):
 derives G(Graphs.admitted c (num x)(num(rank x))).
Proof.
 apply CarrierLaw.project;[exact dx|]. apply conjunction_intro.
 - apply conjunction_intro;[exact dh|]. apply conjunction_intro;apply encode;
    [apply Standard.hull_total|apply Standard.complete_rank with x,Standard.hull_total].
 - apply conjunction_intro;[apply only|].
   pose proof (@only n G c (rank x)) as stable;rewrite Readback.rank_fixed in stable;exact stable.
Qed.
Theorem exact {n} G c x (h:term n)
 (dx:derives G(Carrier.domain c (num x))) (dh:derives G(Carrier.domain c (num(rank x))))
 (actual:derives G(Graphs.admitted c (num x) h)) : derives G(equal h(num(rank x))).
Proof. exact (CarrierLaw.unique G c _ _ _ actual (admitted G c x dx dh)). Qed.
Print Assumptions admitted.
Print Assumptions exact.
