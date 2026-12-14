(** Fixed H sentences for ordinary natural sums, including the top of
    the model. The nine atom registers are three triples of coordinates. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert HOrdinalGraphs HFullNatGraphs HInterpretation
 FullNATInterpretation HFiniteMarginSemantics SumInterpretation.
Unset Implicit Arguments.

Inductive operation := equal | is_zero | order | next | power | plus | times.
Definition atom op i j k := match op with
 | equal=>Eq(Var i)(Var j) | is_zero=>Rel1 0(Var i)
 | order=>Rel2 0(Var i)(Var j) | next=>Rel2 1(Var i)(Var j) | power=>Rel2 2(Var i)(Var j)
 | plus=>Rel3 0(Var i)(Var j)(Var k) | times=>Rel3 1(Var i)(Var j)(Var k)
 end.
Definition index (i j k u:nat) := match u with 0=>i|1=>j|_=>k end.
Definition dual (f:nat->nat) t := 2*f(t/2)+(t mod 2).
Lemma even f i:dual f (2*i)=2*f i.
Proof. unfold dual;replace (2*i) with (i*2) by lia;rewrite Nat.div_mul,Nat.mod_mul by lia;lia. Qed.
Lemma odd f i:dual f (S(2*i))=S(2*f i).
Proof.
 unfold dual;replace(S(2*i))with(1+i*2)by lia;rewrite Nat.div_add,Nat.mod_add by lia;cbn;lia.
Qed.
Lemma source_indices op i j k:atom op i j k=ren(index i j k)(atom op 0 1 2).
Proof. destruct op;reflexivity. Qed.
Lemma pair_indices op i j k:sum_matrix(atom op i j k)=ren(dual(index i j k))(sum_matrix(atom op 0 1 2)).
Proof.
 destruct op;cbn [sum_matrix atom sum_binary_template sum_ternary_template sum_pair_terms List.app];
   unfold sum_instantiate;rewrite ren_subst;
   first [apply(subst_ext_scoped 2);[|apply sum_zero_template_scoped]
         |apply(subst_ext_scoped 4);[|first[apply sum_equality_template_scoped|apply sum_order_template_scoped
                        |apply sum_successor_template_scoped|apply sum_exponent_template_scoped]]
         |apply(subst_ext_scoped 6);[|first[apply sum_addition_template_scoped|apply sum_multiplication_template_scoped]]];
   intros [|[|[|[|[|[|u]]]]]] lt;try lia;cbn [sum_slots nth ren_term];
   rewrite ?even,?odd;reflexivity.
Qed.

Definition cap := index 0 1 2.
Definition target i := 3+dual cap i.
Definition triple i := h_full_nat_add_formula(Var(3+2*i))(Var(4+2*i))(Var i).
Definition ordinary p := full_nat_translation 0 p.
Definition body op :=
 Imp (triple 0) (Imp (triple 1) (Imp (triple 2)
  (Iff (ren cap (ordinary(atom op 0 1 2))) (ren target (ordinary(sum_matrix(atom op 0 1 2))))))).
Definition sentence op := hfm_prefix 9 (body op).
Definition leO i j := Or(mem(Var i)(Var j))(Eq(Var i)(Var j)).
Definition addO i j k := h_full_nat_add_formula(Var i)(Var j)(Var k).
(** At the initial five slots a,b,c,u,v the existential binds w. *)
Definition subpairs := hfm_prefix 5 (Imp(addO 0 1 2)(Imp(leO 3 0)(Imp(leO 4 1)
 (Ex(And(leO 0 3)(addO 4 5 0)))))).
(** At the initial four slots a,b,c,w the existentials bind u and v. *)
Definition covering := hfm_prefix 4 (Imp(addO 0 1 2)(Imp(leO 3 2)
 (Ex(Ex(And(leO 1 2)(And(leO 0 3)(addO 1 0 5))))))).
Record certificate : Prop := {
 atomic : forall op,Provable TH(sentence op);
 subset : Provable TH subpairs;
 cover : Provable TH covering }.
Lemma atom_scoped op : scoped 3(atom op 0 1 2)=true.
Proof. destruct op;reflexivity. Qed.
Lemma atom_wf op : formula_wf TPred(atom op 0 1 2)=true.
Proof. destruct op;reflexivity. Qed.
Lemma atom_bounded op:bounded(atom op 0 1 2).
Proof. destruct op;constructor. Qed.
Lemma triple_wf i:formula_wf TH(triple i)=true.
Proof. unfold triple,h_full_nat_add_formula;apply h_instance_language;[apply h_full_nat_add_template_language|repeat constructor]. Qed.
Lemma language op:formula_wf TH(sentence op)=true.
Proof.
 change(formula_wf TH(body op)=true). unfold body,Iff,And;cbn [formula_wf];rewrite !triple_wf,!formula_wf_ren.
 unfold ordinary. rewrite(full_nat_translation_language 0 _ (atom_wf op)),
    (full_nat_translation_language 0 _ (proj1(proj1(delta0b_correct TPred _) (sum_matrix_delta0 _))));reflexivity.
Qed.
Lemma scope op:closed(sentence op)=true.
Proof.
 change (scoped 9 (body op)=true).
 assert(ls:scoped 3(ordinary(atom op 0 1 2))=true)by(apply full_nat_translation_scoped,atom_scoped).
 assert(rs:scoped 6(ordinary(sum_matrix(atom op 0 1 2)))=true).
 { apply full_nat_translation_scoped,(@sum_matrix_scoped _ 3 (atom_bounded op)(atom_wf op)(atom_scoped op)). }
 assert(a:scoped 9(ren cap(ordinary(atom op 0 1 2)))=true).
 { eapply scoped_ren;[|exact ls]. intros [|[|i]] hi;cbn [cap index];lia. }
 assert(b:scoped 9(ren target(ordinary(sum_matrix(atom op 0 1 2))))=true).
 { eapply scoped_ren;[|exact rs]. intros [|[|[|[|[|[|i]]]]]] hi;try lia;vm_compute;lia. }
 unfold body,Iff,And;cbn [scoped]. rewrite a,b;reflexivity.
Qed.
Print Assumptions pair_indices.
