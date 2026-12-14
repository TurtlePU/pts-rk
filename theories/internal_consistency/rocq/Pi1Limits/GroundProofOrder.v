(** Both signs of a ground comparison have primitive R proofs whose
    intermediate judgments have formation rank at most 13, for all numerals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Pi1Limits Require GroundEmitRules GroundDegreeCases.
From Pi1Limits Require Import GroundProofRanks GroundProofCases.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Local Abbreviation level := GroundDegreeCases.level.
Lemma absurd {n G} (A:formula n) k (room:level A+2<=k) (p:ticket k G falsity) : ticket k G A.
Proof. apply dne,imp_intro;[change(level(neg(neg A))<=k); rewrite !neg_level;lia|].
 eapply move;[exact p|intros;now right]. Defined.
Lemma unequal n G i j (diff:i<>j) : @ticket n 7 G (neg(equal (numeral i)(numeral j))).
Proof. apply scheme; [apply GroundEmitRules.ax_neq,diff|reflexivity]. Defined.
Lemma above n G i b (more:b<i) : @ticket n 13 G (neg(less_equal (numeral i)(numeral b))).
Proof.
 apply imp_intro;[change(7<=13);lia|].
 eapply below with (t:=numeral i)(bound:=b);[lia|change(3<=13);lia|apply assume;[now left|change(6<=13);lia]|].
 intros j hj. apply(mp (equal (numeral i)(numeral j)) falsity 13).
 - apply(lift (k:=7));[lia|apply unequal;lia].
 - apply assume;[now left|change(6<=13);lia].
Defined.
Lemma compare_proof n G i b : @ticket n 13 G
   (flat_disjunction [less_equal (numeral i)(numeral b);less_equal (numeral b)(numeral i)]).
Proof.
 pose proof(inst _ (numeral i) 13 (scheme _ 13 (@GroundEmitRules.ax_compare n b)
    ltac:(change(13<=13);lia) : ticket 13 G _)) as at_i.
 unfold instantiate in at_i. cbn [fsubst flat_disjunction fold_right neg tsubst fin_match] in at_i.
 now rewrite subst_numeral in at_i.
Defined.
Lemma below_numeral n G i b (small:i<=b) : @ticket n 13 G (less_equal(numeral i)(numeral b)).
Proof.
 set (F:=fun yes:bool=>if yes then @less_equal n (numeral i)(numeral b) else less_equal(numeral b)(numeral i)).
 eapply(cases G _ F 13 [true;false]); [change(8<=13);lia|intros [|] member;change(8<=13);lia|apply compare_proof|].
 intros [|] _;unfold F.
 - apply assume;[now left|change(6<=13);lia].
 - destruct(Nat.eq_dec i b)as [->|diff];[apply assume;[now left|change(6<=13);lia]|].
   apply absurd;[change(8<=13);lia|].
   apply(mp (less_equal(numeral b)(numeral i)) falsity 13);[apply above;lia|apply assume;[now left|change(6<=13);lia]].
Defined.
Print Assumptions above.
Print Assumptions below_numeral.
