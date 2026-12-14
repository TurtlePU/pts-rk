(** Soundness of the arithmetic clauses for annotated cutoff operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerMeaning ArithmeticCheckerLeaves ArithmeticCheckerOperations.
Import ListNotations.
Module ArithmeticCheckerTransforms.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerMeaning.ArithmeticCheckerMeaning ArithmeticCheckerLeaves.ArithmeticCheckerLeaves
 ArithmeticCheckerOperations.ArithmeticCheckerOperations ContextLookupCodes.ContextLookupCodes.
Definition binder_code tag A B:=Pair(StructuralCodes.Atom tag)(Pair A B).
Ltac unpack :=repeat match goal with
 |H:exists x,_|-_=>let x:=fresh "x" in let K:=fresh "H" in destruct H as[x K]
 |H:_/\_|-_=>destruct H end.
Ltac identify :=repeat match goal with
 |H:enc ?a = ?n,K:enc ?b = ?n|-_=>
   let E:=fresh "E" in assert(E:a=b)by(apply ArithmeticTreeCodes.encode_injective;change(enc a=enc b);congruence);
   clear K;try subst b
 end.
Ltac codes_equal :=cbn [enc ArithmeticTreeCodes.encode binder_code sort_code var_code pi_code lam_code app_code extend_code];
 repeat match goal with H:enc ?c = ?n|-context[?n]=>rewrite <-H end;reflexivity.
Ltac decide_indices :=
 repeat match goal with
 | |- context[?a <? ?b]=>let E:=fresh "E" in destruct(a<?b)eqn:E;
   [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]
 | |- context[?a =? ?b]=>let E:=fresh "E" in destruct(a=?b)eqn:E;
   [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]
 end;try reflexivity;lia.
Theorem shift_sort_valid:clause_valid shift_sort.
Proof.
 unfold shift_sort;start.
 exists(sort_code(v 2)),(sort_code(v 2));split;[codes_equal|];split;[codes_equal|].
 unfold sort_code;cbn [raw_rename];rewrite nat_roundtrip;reflexivity.
Qed.
Theorem shift_below_valid:clause_valid shift_below.
Proof.
 unfold shift_below;start.
 exists(var_code(v 2)),(var_code(v 2));split;[codes_equal|];split;[codes_equal|].
 unfold var_code;cbn [raw_rename];rewrite nat_roundtrip;cbn [bind];unfold shift_index;
 decide_indices.
Qed.
Theorem shift_above_valid:clause_valid shift_above.
Proof.
 unfold shift_above;start.
 exists(var_code(v 2)),(var_code(S(v 2)));split;[codes_equal|];split;[codes_equal|].
 unfold var_code;cbn [raw_rename];rewrite nat_roundtrip;cbn [bind];unfold shift_index;
 decide_indices.
Qed.
Lemma shift_binder_output tag k a b c d:
 (tag=TPi\/tag=TLam)->raw_rename(shift_index k)a=Some c->
 raw_rename(shift_index(S k))b=Some d->
 raw_rename(shift_index k)(binder_code tag a b)=Some(binder_code tag c d).
Proof.
 intros [-> | ->] HA HB;cbn [binder_code raw_rename];rewrite HA;cbn [bind];
 rewrite(rename_agreement b(lift_renaming(shift_index k))(shift_index(S k)))by apply shift_binder;
 rewrite HB;reflexivity.
Qed.
Theorem shift_binder_valid tag:(tag=TPi\/tag=TLam)->clause_valid(ArithmeticCheckerProgram.ArithmeticCheckerProgram.shift_binder tag).
Proof.
 intro HT;unfold ArithmeticCheckerProgram.ArithmeticCheckerProgram.shift_binder;start;unpack.
 match goal with HA:raw_rename(shift_index(v 0))?a=Some ?c,
  HB:raw_rename(shift_index(S(v 0)))?b=Some ?d|-_=>
  exists(binder_code tag a b),(binder_code tag c d);split;[codes_equal|];split;[codes_equal|];
  apply shift_binder_output;assumption end.
Qed.
Theorem shift_application_valid:clause_valid shift_application.
Proof.
 unfold shift_application;start;unpack.
 match goal with EA:enc ?a=v 1,EB:enc ?b=v 2,EC:enc ?c=v 3,ED:enc ?d=v 4|-_=>
  exists(app_code a b),(app_code c d);split;[codes_equal|];split;[codes_equal|]
 end.
 unfold app_code;cbn [raw_rename];repeat match goal with H:raw_rename _ _=Some _|-_=>rewrite H end;reflexivity.
Qed.
Theorem subst_sort_valid:clause_valid subst_sort.
Proof.
 unfold subst_sort;start;unpack.
 match goal with HU:enc ?u=v 1|-_=>exists u,(sort_code(v 3)),(sort_code(v 3));split;[exact HU|]end.
 split;[codes_equal|];split;[codes_equal|];unfold sort_code;cbn [raw_replace];rewrite nat_roundtrip;reflexivity.
Qed.
Theorem subst_below_valid:clause_valid subst_below.
Proof.
 unfold subst_below;start;unpack.
 match goal with HU:enc ?u=v 1|-_=>exists u,(var_code(v 3)),(var_code(v 3));split;[exact HU|]end.
 split;[codes_equal|];split;[codes_equal|];unfold var_code;cbn [raw_replace];rewrite nat_roundtrip;
 cbn [bind];unfold replacement;decide_indices.
Qed.
Theorem subst_selected_valid:clause_valid subst_selected.
Proof.
 unfold subst_selected;start;unpack.
 match goal with HU:enc ?u=v 1|-_=>exists u,(var_code(v 0)),u;split;[exact HU|];split;[codes_equal|];split;[exact HU|]end.
 unfold var_code;cbn [raw_replace];rewrite nat_roundtrip;cbn [bind];unfold replacement;
 rewrite Nat.ltb_irrefl,Nat.eqb_refl;reflexivity.
Qed.
Theorem subst_above_valid:clause_valid subst_above.
Proof.
 unfold subst_above;start;unpack.
 match goal with HU:enc ?u=v 1|-_=>exists u,(var_code(S(v 4))),(var_code(v 4));split;[exact HU|]end.
 split;[codes_equal|];split;[codes_equal|];unfold var_code;cbn [raw_replace];rewrite nat_roundtrip;
 cbn [bind];unfold replacement;decide_indices.
Qed.
Lemma subst_binder_output tag k u u' a b c d:
 (tag=TPi\/tag=TLam)->raw_rename S u=Some u'->raw_replace(replacement k u)a=Some c->
 raw_replace(replacement(S k)u')b=Some d->
 raw_replace(replacement k u)(binder_code tag a b)=Some(binder_code tag c d).
Proof.
 intros [-> | ->] HU HA HB;cbn [binder_code raw_replace];rewrite HA;cbn [bind];
 rewrite(replace_agreement b(lift_replacement(replacement k u))(replacement(S k)u'))
 by(apply replacement_binder,HU);rewrite HB;reflexivity.
Qed.
Theorem subst_binder_valid tag:(tag=TPi\/tag=TLam)->clause_valid(subst_binder tag).
Proof.
 intro HT;unfold subst_binder;start;unpack;identify.
 match goal with HU:enc ?u=v 1,HA:enc ?a=v 2,HB:enc ?b=v 3,HC:enc ?c=v 4,HD:enc ?d=v 5|-_=>
  exists u,(binder_code tag a b),(binder_code tag c d);split;[exact HU|];split;[codes_equal|];split;[codes_equal|]
 end.
 eapply subst_binder_output;eassumption.
Qed.
Theorem subst_application_valid:clause_valid subst_application.
Proof.
 unfold subst_application;start;unpack;identify.
 match goal with HU:enc ?u=v 1,HA:enc ?a=v 2,HB:enc ?b=v 3,HC:enc ?c=v 4,HD:enc ?d=v 5|-_=>
  exists u,(app_code a b),(app_code c d);split;[exact HU|];split;[codes_equal|];split;[codes_equal|]
 end.
 unfold app_code;cbn [raw_replace];repeat match goal with H:raw_replace _ _=Some _|-_=>rewrite H end;reflexivity.
Qed.
Theorem lookup_zero_valid:clause_valid lookup_zero.
Proof.
 unfold lookup_zero;start;unpack.
 match goal with HG:enc ?g=v 0,HA:enc ?a=v 1,HB:enc ?b=v 2|-_=>
  exists(extend_code g a),b;split;[codes_equal|];split;[exact HB|]
 end.
 cbn [extend_code raw_lookup];eapply eq_trans;[symmetry;apply rename_agreement;apply shift_zero|eassumption].
Qed.
Theorem lookup_successor_valid:clause_valid lookup_successor.
Proof.
 unfold lookup_successor;start;unpack;identify.
 match goal with HG:enc ?g=v 0,HA:enc ?a=v 1,HB:enc ?b=v 4|-_=>
  exists(extend_code g a),b;split;[codes_equal|];split;[exact HB|]
 end.
 cbn [extend_code raw_lookup];match goal with H:raw_lookup _ _=Some _|-_=>rewrite H end;cbn [bind].
 eapply eq_trans;[symmetry;apply rename_agreement;apply shift_zero|eassumption].
Qed.
Theorem maximum_left_valid:clause_valid maximum_left.
Proof. unfold maximum_left;start;lia. Qed.
Theorem maximum_right_valid:clause_valid maximum_right.
Proof. unfold maximum_right;start;lia. Qed.
End ArithmeticCheckerTransforms.
Print Assumptions ArithmeticCheckerTransforms.subst_binder_valid.
Print Assumptions ArithmeticCheckerTransforms.lookup_successor_valid.
