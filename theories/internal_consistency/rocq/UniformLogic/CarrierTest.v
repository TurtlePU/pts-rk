(** The former level template was exactly the table clause, with four
    existential table registers and the bounded terminal rank. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic RowProof Selector StandardLevel.
Import ListNotations FirstOrder FunctionalSyntax.

Definition former := Ex 2 (Ex 3 (Ex 4 (Ex 5 (witness 9 (V 1) checked)))).
Example former_is_tables : former = tables := eq_refl.
Definition zeros (_ : nat) := 0.
Lemma all_ground_rows c b i x (C:c<>10)(B:b<>10) :
 proves zeros (row (V c) (V b) (N i) (N x)).
Proof. apply yes; [exact B|exact C|stable|stable|exists 0;reflexivity]. Qed.
Lemma zero_function v (R : expr -> expr -> stmt) (cap : v 1 = 0) :
 proves v (functional 6 7 8 R (V 1)).
Proof.
 apply bounded_intro; [discriminate|intros i I]. apply bounded_intro; [discriminate|intros x X].
 apply bounded_intro; [discriminate|intros y Y]. apply consequent,eq_yes.
 change (x=y); change (x<=v 1) in X; change (y<=v 1) in Y; lia.
Qed.
Lemma no_increments v (R op : expr -> expr -> stmt) k (distinct:k<>6) (last:v k=0) :
 proves v (increment R op (V k) (V 1)).
Proof.
 apply bounded_intro; [lia|intros i I]. apply vacuous,entails_not_not,eq_yes.
 cbn [value]; unfold set; rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _)distinct);lia.
Qed.
Lemma zero_body : proves zeros checked.
Proof.
 repeat apply both.
 - apply zero_function;reflexivity.
 - apply zero_function;reflexivity.
 - apply all_ground_rows;discriminate.
 - apply all_ground_rows;discriminate.
 - apply yes; [discriminate|discriminate|stable|stable|exists 0;reflexivity].
 - apply yes; [discriminate|discriminate|stable|stable|exists 0;reflexivity].
 - apply no_increments; [discriminate|reflexivity].
 - apply no_increments; [discriminate|reflexivity].
Qed.
Theorem former_accepts_zero {n} G : @derives n G (fm (set (valuation zero) 1 zero) former).
Proof.
 assert (pay : proves zeros former).
 { apply (put _ _ _ 0),(put _ _ _ 0),(put _ _ _ 0),(put _ _ _ 0),(put _ _ _ 0),both.
   - apply le_yes;reflexivity.
   - intros m D; eapply eq_ind_r; [exact (zero_body m D)|apply fm_ext].
     intro i;unfold set,zeros,names;repeat match goal with |- context[Nat.eqb ?a ?b] => destruct (Nat.eqb a b) end;reflexivity. }
 eapply eq_ind_r;[exact (pay n G)|apply fm_ext].
 intro i;unfold valuation,empty,set,zeros,names;repeat match goal with |- context[Nat.eqb ?a ?b] => destruct (Nat.eqb a b) end;reflexivity.
Qed.
Theorem revised_rejects_zero {n} G : @derives n G (neg (level zero zero)).
Proof.
 apply implication_intro.
 eapply implication_elim; [exact (above_bound _ 1 0 ltac:(lia))|].
 exact (conjunction_left _ _ _ _ (conjunction_right _ _ _ _ (conjunction_left _ _ _ _ (here_rule G (level zero zero))))).
Qed.
Print Assumptions former_accepts_zero.
Print Assumptions revised_rejects_zero.

(** Read a table row at arbitrary R terms. Register 6 is the input and
    register 7 is the output. Register 10 remains the quotient binder. *)
Definition row_base {n} (c b x:term n) := set (set (set (@empty n) 2 c) 3 b) 7 x.
Definition edge {n} (c b i x:term n) :=
 fm (set (row_base c b x) 6 i) (power (V 6) (V 7)).
Lemma index_move {n} G (c b i j x:term n) :
 derives G(equal i j) -> derives G(edge c b i x) -> derives G(edge c b j x).
Proof. apply replace_name. Qed.

Lemma inside {n} G (e:nat->term n) i k A x (apart:i<>k)
 (all:derives G(fm e(within i(V k)A)))(fits:derives G(less_equal x(e k))):
 derives G(fm(set e i x)A).
Proof.
 pose proof(all_read G e i (Arr(Le(V i)(V k))A)x all) as rule.
 cbn [fm tm] in rule; unfold set at 1 2 in rule.
 rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq k i) ltac:(congruence)) in rule.
 exact(implication_elim _ _ _ _ rule fits).
Qed.
Definition relation (power_table:bool) := if power_table then power else rank.
Definition pair_check (R:expr->expr->stmt) :=
 Arr(Both(R(V 6)(V 7))(R(V 6)(V 8)))(Eq(V 7)(V 8)).
Lemma single {n} G (e:nat->term n) (p:bool) i x y
 (c:=if p then e 2 else e 4)(b:=if p then e 3 else e 5)
 (law:derives G(fm e(functional 6 7 8 (relation p)(V 1))))
 (I:derives G(less_equal i(e 1)))(X:derives G(less_equal x(e 1)))(Y:derives G(less_equal y(e 1)))
 (l:derives G(edge c b i x))(r:derives G(edge c b i y)):
 derives G(equal x y).
Proof.
 pose(body:=pair_check(relation p)).
 pose(a:=inside G e 6 1 (within 7(V 1)(within 8(V 1)body)) i ltac:(discriminate) law I).
 pose(f:=inside G (set e 6 i) 7 1 (within 8(V 1)body) x ltac:(discriminate) a X).
 pose(g:=inside G (set(set e 6 i)7 x)8 1 body y ltac:(discriminate) f Y).
 destruct p; exact(implication_elim _ _ _ _ g (conjunction_intro _ _ _ _ l r)).
Qed.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Definition bounds {n} (z:term n) :=
 implication (less_equal zero z) (implication (less_equal (numeral 1) z)
   (implication (less_equal z z) (equal z (numeral 1)))).
Lemma read_body {n} G (e:nat->term n) (height:e 0=zero)
 (body:derives G(fm e checked))(fit:derives G(less_equal(e 9)(e 1)))
 (Z:derives G(less_equal zero(e 1)))(O:derives G(less_equal(numeral 1)(e 1)))
 (self:derives G(less_equal(e 1)(e 1))):derives G(equal(e 1)(numeral 1)).
Proof.
 pose(rank0:=lhs(rhs(rhs(rhs body)))).
 pose proof (lhs (rhs (rhs (rhs (rhs body))))) as rank_last.
 change(derives G(edge (e 4)(e 5)(e 0)(e 9))) in rank_last;rewrite height in rank_last.
 pose(r:=single G e false zero zero (e 9) (lhs(rhs body)) Z Z fit rank0 rank_last).
 pose(pow1:=lhs(rhs(rhs body))).
 pose(powz:=lhs(rhs(rhs(rhs(rhs(rhs body)))))).
 pose(at0:=index_move G(e 2)(e 3)(e 9)zero(e 1)(eq_sym_rule _ _ _ r)powz).
 exact(single G e true zero (e 1)(numeral 1) (lhs body) Z self O at0 pow1).
Qed.

Lemma body_bounds {n} G (e:nat->term n) (height:e 0=zero)
 (body:derives G(fm e checked))(fit:derives G(less_equal(e 9)(e 1))):
 derives G(bounds(e 1)).
Proof.
 apply implication_intro,implication_intro,implication_intro.
 eapply (read_body _ e height).
 - apply under,under,under;exact body.
 - apply under,under,under;exact fit.
 - apply under,under,here_rule.
 - apply under,here_rule.
 - apply here_rule.
Qed.
Lemma take_table {n} G (e:nat->term n) i A z (some:derives G(fm e(Ex i A)))
 (use:forall D,derives D(fm(up e i)A)->derives D(bounds(trename fsucc z))):
 derives G(bounds z).
Proof.
 eapply existential_elim;[exact some|]. apply use,here_rule.
Qed.
Lemma tables_at_zero {n} G (z:term n)
 (h:derives G(fm(set(valuation zero)1 z)tables)):derives G(bounds z).
Proof.
 unfold tables,witness in h.
 eapply (take_table _ _ _ _ _ h);intros D table.
 do 4 (eapply (take_table _ _ _ _ _ table);clear table;let ctx:=fresh "ctx" in intros ctx table).
 match type of table with derives ?ctx (fm ?e _) =>
   exact (body_bounds ctx e eq_refl (rhs table)(lhs table)) end.
Qed.
Theorem zero_level_value {n} G (z:term n) (h:derives G(level zero z)):derives G(equal z(numeral 1)).
Proof.
 pose(cap:=lhs h). pose(f:=tables_at_zero G z(rhs h)).
 exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ (implication_elim _ _ _ _ f (lhs cap)) (lhs(rhs cap)))
  (lhs(rhs(rhs cap)))).
Qed.
Theorem zero_level_exact : @derives 0 [] (universal
 (FunctionalSyntax.iff (level zero (variable fzero)) (equal (variable fzero) (numeral 1)))).
Proof.
 apply universal_intro,conjunction_intro.
 - apply implication_intro,zero_level_value,here_rule.
 - apply implication_intro.
   eapply (replace_name _ (valuation zero) 1 level_template (numeral 1) (variable fzero)).
   + apply eq_sym_rule,here_rule.
   + exact (StandardLevel.standard _ _ 0).
Qed.
Print Assumptions zero_level_value.
Print Assumptions zero_level_exact.
