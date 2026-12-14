(** Bounded EA comprehension on ordinary assignment words. With radix
    2^width = D, field i is the ith base-D digit, including for nonstandard
    word and row length. Each fixed formula has its own Boolean row. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAProofSyntaxAtoms
 HSetSemantics EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
 EANativeOrder EANativeTowerSemantics EANativeEvalTactics EANativeFieldSemantics EANativeFields EAAckermannBits
 EAAckermannNumerals EAAckermannModelCarrier EAAckermannInterpretationSyntax
 EAAckermannInterpretation EABoundedBooleanRows.
Import ListNotations.
Unset Implicit Arguments.

Definition bind_digit j sigma i :=
 if Nat.eqb i j then Var 0 else ren_term S (sigma i).

Fixpoint unpack slots c D n word width sigma p :=
 match slots with
 | 0 => eai_formula c D n D D sigma p
 | S j => eai_exists D (And
     (field_formula (ren_term S word) (ren_term S width) (eap_small j) (Var 0))
     (unpack j (ren_term S c) (ren_term S D) (ren_term S n)
       (ren_term S word) (ren_term S width) (bind_digit j sigma) p))
 end.

Lemma bounded_unpack slots : forall c D n word width sigma p,
 term_wf TEA c=true -> term_wf TEA D=true -> term_wf TEA n=true ->
 term_wf TEA word=true -> term_wf TEA width=true -> (forall i,term_wf TEA(sigma i)=true) ->
 delta0b TEA(unpack slots c D n word width sigma p)=true.
Proof.
 induction slots;intros;cbn [unpack].
 - apply eai_formula_delta0;auto.
 - apply eai_exists_delta0;auto. apply eai_and_delta0.
   + apply field_formula_delta0; rewrite ?term_wf_ren;auto using eap_small_language.
   + apply IHslots;rewrite ?term_wf_ren;auto.
     intro i;unfold bind_digit;destruct(i =? slots);[reflexivity|now rewrite term_wf_ren].
Qed.

Definition test slots p:=unpack slots (Var 1)(Var 2)(Var 3)(Var 0)(Var 4)(fun _=>zero)p.

Section Rows.
Context (M:ea_rel_structure)(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Variable c D n width:er_carrier M.
Variable z:eah_carrier M D.
Let H:=eah_structure M c D n D D z.

Lemma index_value j rho i:
 er_term_denote M rho(eap_small j)i <-> eaa_index_value M j i.
Proof.
 revert i;induction j;intro i;[reflexivity|].
 change ((exists a, er_term_denote M rho(eap_small j)a /\ er_successor M a i) <-> exists a,eaa_index_value M j a /\ er_successor M a i).
 split;intros [a [v sn]];exists a;split;[now apply IHj|exact sn|now apply IHj|exact sn].
Qed.

Definition digits slots word (tau:nat->eah_carrier M D) :=
 forall j,j<slots -> forall i,eaa_index_value M j i ->
 ean_field M word width i (eah_value M D (tau j)).

Lemma decode slots : forall tc tD tn tw tb sigma p rho tau word,
 formula_wf TH p=true -> er_term_denote M rho tc c -> er_term_denote M rho tD D ->
 er_term_denote M rho tn n -> er_term_denote M rho tw word -> er_term_denote M rho tb width ->
 digits slots word tau ->
 (forall i,slots<=i->er_term_denote M rho(sigma i)(eah_value M D(tau i))) ->
 (er_formula_denote M rho(unpack slots tc tD tn tw tb sigma p) <-> er_formula_denote H tau p).
Proof.
 induction slots as [|j ih];intros tc tD tn tw tb sigma p rho tau word wf hc hd hn he hw ds env.
 - apply(eai_formula_denote M classic hm c D n D D z p wf);auto;intros;apply env;lia.
 - cbn [unpack]. rewrite(eai_exists_denote M classic hm rho tD _ D hd).
   assert(branch:forall x, er_formula_denote M (er_extend M x rho)
     (field_formula (ren_term S tw)(ren_term S tb)(eap_small j)(Var 0)) <->
     er_equality M x (eah_value M D(tau j))).
   { intro x;set(s:=er_extend M x rho).
     destruct(er_term_total M A s(eap_small j))as [i idx].
     pose proof(ds j ltac:(lia) i (proj1(index_value j s i)idx))as field.
     rewrite(ean_field_denote M classic A s (ren_term S tw)(ren_term S tb)(eap_small j)(Var 0) word width i x
       ltac:(unfold s;enc_eval A) ltac:(unfold s;enc_eval A) idx (er_var_eval M A s 0)).
     split;[intro v;eapply ean_field_unique;eauto|].
     intro same;apply(proj2(ean_field_proper M classic A word word width width i i x _
       (er_eq_refl M A word)(er_eq_refl M A width)(er_eq_refl M A i)same)),field. }
   assert(rest:forall x, er_equality M x(eah_value M D(tau j)) ->
    (er_formula_denote M (er_extend M x rho)
       (unpack j (ren_term S tc)(ren_term S tD)(ren_term S tn)
         (ren_term S tw)(ren_term S tb)(bind_digit j sigma)p) <-> er_formula_denote H tau p)).
   { intros x eqx;apply(ih _ _ _ _ _ _ _ _ _ word);try assumption;try(enc_eval A).
     - intros i hi;apply ds;lia.
     - intros i hi;unfold bind_digit;destruct(Nat.eqb_spec i j)as [->|ne].
       + exact eqx.
       + apply(proj2(enc_term_lift M rho (sigma i)x _)),env;lia. }
   split.
   + intros [x [fit both]];apply (er_and_denote M classic) in both as [matchx ok].
     apply branch in matchx;exact(proj1(rest x matchx)ok).
   + intro ok;exists(eah_value M D(tau j));split;[apply eah_value_bound|].
     apply(proj2(er_and_denote M classic _ _ _));split;
       [apply branch,er_eq_refl,A|apply(proj2(rest _ (er_eq_refl M A _))),ok].
Qed.

Theorem row slots p length (wf:formula_wf TH p=true) :
 exists b, enc_exp_fits M b length /\ forall word tau,
 digits slots word tau -> (forall i,slots<=i->er_zero M(eah_value M D(tau i))) ->
 (eaa_member M word b <-> ~er_order M length word /\ er_formula_denote H tau p).
Proof.
 set(rho:=enc_values M [c;D;n;width]).
 destruct(ecs_boolean_row_exists M classic hm (test slots p)rho length
   ltac:(apply bounded_unpack;reflexivity))as [b [paid members]].
 exists b;split;[exact paid|]. intros word tau ds tail;rewrite members.
 unfold test;rewrite(decode slots (Var 1)(Var 2)(Var 3)(Var 0)(Var 4)(fun _=>zero)p(er_extend M word rho) tau word wf
 (er_var_eval M A _ 1)(er_var_eval M A _ 2)(er_var_eval M A _ 3)(er_var_eval M A _ 0)
 (er_var_eval M A _ 4) ds tail);reflexivity.
Qed.
(** A whole valuation for any word, obtained by finite selection on the
    number of syntactic slots. Bits above the last slot are irrelevant. *)
Theorem valuation slots word (radix:er_exponent M width D)
 (hz:er_zero M(eah_value M D z)) :
 exists tau, digits slots word tau /\ forall i, slots<=i -> er_zero M(eah_value M D(tau i)).
Proof.
 induction slots as [|j [tau [ds tail]]].
 - exists(fun _=>z);split;[intros i hi;lia|auto].
 - set(rho:=fun _:nat=>word).
   destruct(er_term_total M A rho (eap_small j))as [index idx].
   destruct(ean_field_total M classic hm word width index)as [value [_ field]].
   pose(v:=exist _ value (ean_field_fits M hm word width index value field D radix):eah_carrier M D).
   exists(fun i=>if Nat.eqb i j then v else tau i).
   split.
   + intros i hi ix num;destruct(Nat.eqb_spec i j)as [->|ne].
     * assert(same:er_equality M index ix) by
         (apply(er_term_unique M A rho(eap_small j));[exact idx|now apply index_value]).
       exact(proj1(ean_field_proper M classic A word word width width index ix value value
         (er_eq_refl M A word)(er_eq_refl M A width)same(er_eq_refl M A value))field).
     * apply ds;[lia|exact num].
   + intros i hi;destruct(Nat.eqb_spec i j);[lia|apply tail;lia].
Qed.
End Rows.

(** Read the logarithm of the radix from the next physical tower cell. *)
Theorem radix_from_head M (classic:h_classical)(hm:er_model M) c D n l z
 (sn:er_successor M l n)(hz:er_zero M z)(head:ean_field M c D z D)
 (trace:ent_tower_trace M c D n D):
 exists width, er_exponent M width D.
Proof.
 pose(A:=er_model_algebra M hm).
 destruct trace as (bottom & end_index & h0 & hn & size & last & top & steps).
 destruct(er_unary_total M A 0 z)as [one ho].
 pose proof(proj1(ean_successor_order M classic hm z l one n ho sn)
   (ean_zero_le M classic hm z l hz)) as in_range.
 destruct(steps z one (ean_zero_le M classic hm z n hz) ho in_range)
   as (w & d & wb & db & left & right & edge).
 exists w. exact(proj1(er_unary_proper M A 1 w w d D (er_eq_refl M A w)
   (ean_field_unique M classic hm c D z d D right head))edge).
Qed.
Theorem tower_row M (classic:h_classical)(hm:er_model M) c D n l (z:eah_carrier M D)
 (sn:er_successor M l n)(hz:er_zero M(eah_value M D z))(head:ean_field M c D(eah_value M D z)D)
 (trace:ent_tower_trace M c D n D) slots p length (wf:formula_wf TH p=true):
 exists width b, er_exponent M width D /\ enc_exp_fits M b length /\ forall word,
 exists tau, digits M D width slots word tau /\
 (eaa_member M word b <-> ~er_order M length word /\
   er_formula_denote (eah_structure M c D n D D z) tau p).
Proof.
 destruct(radix_from_head M classic hm c D n l _ sn hz head trace)as [width radix].
 destruct(row M classic hm c D n width z slots p length wf)as [b [paid read]].
 exists width,b;split;[exact radix|split;[exact paid|]].
 intro word;destruct(valuation M classic hm D width z slots word radix hz)as [tau [ds tail]].
 exists tau;split;[exact ds|exact(read word tau ds tail)].
Qed.
Print Assumptions bounded_unpack.
Print Assumptions decode.
Print Assumptions row.
Print Assumptions valuation.
Print Assumptions radix_from_head.
Print Assumptions tower_row.
