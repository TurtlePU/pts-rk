(** One closed EA deduction per finite vocabulary. Registers after the five
    universals are L,c,D,n,width. Under a query the additional front
    registers are word,data,period. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Setoid Lia.
From Hw Require Import EAProofSyntaxAtoms EABoundedBooleanRows EAAckermannInterpretationSyntax.
From Pi1Limits Require Export FiniteCostPackRows.
From Pi1Limits Require FiniteCostRows FiniteCostDiagram FiniteCostEA.
From ModelTruth Require Assignment Table.
Import ListNotations.
Unset Implicit Arguments.
Open Scope nat_scope.

Definition place i:=match i with O=>0|1=>4|2=>5|3=>6|_=>7 end.
Definition cell slots p:=bounded_forall(Var 2)
 (Iff(formula_of(query(Var 2)(Var 1)(eap_small(Table.id p))(Var 0)))
     (ren place(FiniteCostRows.test slots p))).
Fixpoint columns slots xs:=match xs with []=>Eq zero zero|p::qs=>And(cell slots p)(columns slots qs) end.
Definition max_address xs L:=at_address(eap_small(FiniteCostDiagram.highest xs))L.
Definition period_fee B:=exp2(mul B B).
Definition payload_fee B:=exp2(mul(add B one)(t_factor(period_fee B)B)).
Definition matrix slots xs:=
 bounded_exists(period_fee(max_address xs(Var 0)))
  (bounded_exists(payload_fee(max_address xs(Var 1)))
   (And(le one(Var 1))(columns slots xs))).
Definition sentence slots xs:=All(All(All(All(All(matrix slots xs))))).

Lemma ren_number f n:ren_term f(eap_small n)=eap_small n.
Proof. induction n;[reflexivity|cbn;now rewrite IHn]. Qed.
Lemma language slots xs:formula_wf TEA(sentence slots xs)=true.
Proof.
 change(formula_wf TEA(matrix slots xs)=true);unfold matrix;repeat apply bounded_exists_language;
 try (unfold payload_fee,period_fee,max_address,at_address,t_factor;cbn [term_wf add mul exp2 one zero succ];
   now rewrite !eap_small_language).
 change(formula_wf TEA(columns slots xs)=true).
 induction xs as [|p qs ih];[reflexivity|].
 change(formula_wf TEA(cell slots p) && formula_wf TEA(columns slots qs)=true).
 rewrite ih,andb_true_r;apply bounded_forall_language;[reflexivity|].
 pose proof(proj1(proj1(delta0b_correct _ _)(FiniteCostRows.bounded_unpack slots
    (Var 1)(Var 2)(Var 3)(Var 0)(Var 4)(fun _=>zero)p eq_refl eq_refl eq_refl eq_refl eq_refl (fun _=>eq_refl))))as small.
 assert(left:formula_wf TEA(formula_of(query(Var 2)(Var 1)(eap_small(Table.id p))(Var 0)))=true).
 { apply bounded_exists_language;[reflexivity|]. unfold at_address;cbn [formula_of query term_wf formula_wf add mul succ];rewrite ren_number,!eap_small_language;reflexivity. }
 fold (FiniteCostRows.test slots p) in small.
 unfold Iff,And;cbn [formula_wf];rewrite !formula_wf_ren,left,small;reflexivity.
Qed.
Lemma scope slots xs:closed(sentence slots xs)=true.
Proof.
 change(scoped 5(matrix slots xs)=true);unfold matrix;repeat apply bounded_exists_scoped;
 try (unfold payload_fee,period_fee,max_address,at_address,t_factor;cbn [scoped_term add mul exp2 one zero succ];
   now rewrite !eap_small_scoped).
 change(scoped 7(columns slots xs)=true).
 induction xs as [|p qs ih];[reflexivity|].
 change(scoped 7(cell slots p) && scoped 7(columns slots qs)=true);rewrite ih,andb_true_r.
 apply bounded_forall_scoped;[reflexivity|].
 assert(right:scoped 8(ren place(FiniteCostRows.test slots p))=true).
 { eapply scoped_ren with(n:=Assignment.slots(FiniteCostRows.test slots p));
   [intros [|[|[|[|i]]]] _;cbn;lia|apply FiniteCostEA.slots;lia]. }
 assert(left:scoped 8(formula_of(query(Var 2)(Var 1)(eap_small(Table.id p))(Var 0)))=true).
 { apply bounded_exists_scoped;[reflexivity|].
   unfold at_address;cbn [formula_of query scoped_term scoped add mul succ];rewrite ren_number,!eap_small_scoped;reflexivity. }
 unfold Iff,And;cbn [scoped];rewrite left,right;reflexivity.
Qed.

Open Scope pack_scope.
Lemma number_term {M} env k: @interpret M env(eap_small k)=number k.
Proof. induction k;[reflexivity|cbn;now rewrite IHk]. Qed.
Section Deduction.
Context (M:ea_rel_structure)(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Local Abbreviation env_at rho:=(fun i=>@lit M(rho i)).
Lemma put rho b p x (fit:lit x<=interpret(env_at rho)b) (yes:er_formula_denote M(er_extend M x rho)p):
 er_formula_denote M rho(bounded_exists b p).
Proof.
 destruct(er_term_total M A rho b)as [v hb].
 apply(proj2(enc_bounded_exists_denote M classic A rho b p v hb));exists x;split;[|exact yes].
 pose proof(proj2(interpretation hm (env_at rho)rho ltac:(intro;apply er_eq_refl,A) b v)hb)as den.
 exact(proj1(orders hm (lit x) _ x v (er_eq_refl M A x) den)fit).
Qed.
Lemma cell_read slots p rho :
 let ctx:=fun j=>rho(match j with O=>3%nat|1%nat=>4%nat|2%nat=>5%nat|_=>6%nat end) in
 (forall i word,eval(id p)i -> er_order M word(rho 2%nat) ->
   (physical_entry (M:=M)(rho 1%nat)(rho 0%nat)i word <-> reads slots ctx p word)) ->
 er_formula_denote M rho(cell slots p).
Proof.
 intros ctx read;unfold cell;apply(proj2(enc_bounded_forall_denote M A rho _ _ _ (er_var_eval M A rho 2))).
 intros word hi;set(r:=er_extend M word rho);apply(proj2(er_iff_denote M classic r _ _)).
 destruct(total hm (id p))as [i iv].
 pose proof(read i word iv hi)as row.
 assert(left:er_formula_denote M r(formula_of(query(Var 2)(Var 1)(eap_small(Table.id p))(Var 0))) <->
      physical_entry (M:=M)(rho 1%nat)(rho 0%nat)i word).
 { unfold physical_entry;rewrite <-(sound classic hm _ (env_at r)r ltac:(intro;apply er_eq_refl,A)).
   set(s:=enc_values M [rho 1%nat;rho 0%nat;i;word]).
   rewrite <-(sound classic hm _ (env_at s)s ltac:(intro;apply er_eq_refl,A)).
   unfold query,at_address;cbn [formula_of holds interpret ren_term];rewrite ren_number;unfold mul,add,succ;cbn [interpret].
   assert(ie:id p==lit i)by(apply(proj2(values hm _ (lit i)i i iv (er_eq_refl M A i))),er_eq_refl,A).
   unfold id in ie;split;intros [q [fit hit]];exists q;split;try exact fit.
   - rewrite !number_term in hit;setoid_rewrite ie in hit;exact hit.
   - rewrite !number_term;setoid_rewrite ie;exact hit. }
 rewrite left,row,er_formula_denote_ren by exact A;unfold reads.
 apply er_formula_valuation_proper;[exact A|intros [|[|[|[|j]]]];apply er_eq_refl,A].
Qed.

Theorem construct slots xs rho width n D c L:
 er_formula_denote M (er_extend M L(er_extend M c(er_extend M D(er_extend M n(er_extend M width rho)))))
 (matrix slots xs).
Proof.
 set(s:=er_extend M L(er_extend M c(er_extend M D(er_extend M n(er_extend M width rho))))).
 set(ctx:=fun j=>match j with O=>c|1%nat=>D|2%nat=>n|_=>width end).
 destruct(from_tests classic hm L slots ctx xs)as [per [data [pc [dc [pos read]]]]].
 unfold matrix;apply(put s _ _ per);[unfold period_fee,max_address,at_address;
     cbn [interpret exp2 mul add];rewrite !number_term;exact pc|].
 set(t:=er_extend M per s);apply(put t _ _ data);[unfold payload_fee,period_fee,max_address,at_address,t_factor;
     cbn [interpret exp2 mul add];rewrite !number_term;exact dc|].
 set(r:=er_extend M data t). apply(proj2(er_and_denote M classic _ _ _));split.
 - apply(proj1(sound classic hm (order one(Var 1))(env_at r) r ltac:(intro;apply er_eq_refl,A))),pos.
 - assert(rows:forall ys,incl ys xs -> er_formula_denote M r(columns slots ys)).
   { induction ys as [|p qs ih];intro subset.
     - apply er_eq_reflexive,A.
     - apply(proj2(er_and_denote M classic _ _ _));split.
       + apply cell_read;intros i word iv hi;transitivity(reads slots ctx p word).
         * exact(read p (subset p (or_introl eq_refl)) _ _ iv hi).
         * apply er_formula_valuation_proper;[exact A|intros [|[|[|[|j]]]];apply er_eq_refl,A].
       + apply ih;intros q seen;apply subset;right;exact seen. }
   apply rows,incl_refl.
Qed.
End Deduction.
Theorem universal (classic:h_classical) slots xs:Provable TEA(sentence slots xs).
Proof.
 apply(@ea_model_semantic_completeness classic);[apply language|apply scope|].
 intros M hm rho width n D c L;apply construct;assumption.
Qed.
Print Assumptions construct.
Print Assumptions universal.
