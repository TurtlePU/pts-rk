(** Fresh constants name the same tuple throughout a deduction.  Saturating
    the two atomic predicates suffices for arbitrary answer-relative H
    formulas, even when the carrier and its basic predicates are undecidable. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia Vectors.Vector.
From Hw Require Import Theories Hilbert HSetoidSemantics FOLBridgeSyntax HModelCompleteness HModelCompactness.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeR RelativeFOL RelativeRecovery FirstOrderModel.
Unset Implicit Arguments.
#[local] Existing Instance hmc_functions.
#[local] Existing Instance h_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Definition truth D I B rho (p:hmc_formula):=RelativeFOL.truth D I B rho p.
Section Models.
Variable D:Type.
Variable I:@FragmentCore.interp hmc_functions h_fol_predicates D.
Variable B:Prop.
Variable d:D.
Variables eqv mem:D->D->Prop.
Definition model:h_setoid_structure:={|hs_carrier:=D;hs_equality:=eqv;hs_membership:=mem;
 hs_hierarchy:=fun x=>@FragmentCore.i_func _ _ D I None(FOLBridgeSyntax.h_vec1 x);hs_default:=d|}.
Definition atom (b:bool) x y:=@FragmentCore.i_atom _ _ D I b(FOLBridgeSyntax.h_vec2 x y).
Definition compares:=forall (b:bool) x y,atom b x y <-> RelativeR.J B((if b then eqv else mem)x y).
Lemma term_at v t:term_wf TH t=true ->
 RelativeFOL.eval D I B v (hmc_encode_term t)=hs_term_denote model v t.
Proof. unfold RelativeFOL.eval;induction t;cbn;intro ok;try discriminate;[reflexivity|].
 destruct n;cbn in ok;try discriminate;now rewrite IHt. Qed.
Lemma read (cmp:compares) p:formula_wf TH p=true ->forall v,
 truth D I B v(hmc_encode p) <-> RelativeRecovery.interpret B model v p.
Proof.
 induction p as [a c|f a|f a c|f a c e|p ih q jh|p ih|p ih];intros ok v;
 cbn [formula_wf] in ok;try discriminate.
 - apply andb_true_iff in ok as [wa wc].
   change(atom true (RelativeFOL.eval D I B v(hmc_encode_term a))(RelativeFOL.eval D I B v(hmc_encode_term c))
     <-> RelativeR.J B(eqv (hs_term_denote model v a)(hs_term_denote model v c))).
   rewrite(term_at v a wa),(term_at v c wc);apply cmp.
 - destruct f;try discriminate;apply andb_true_iff in ok as [wa wc].
   change(atom false (RelativeFOL.eval D I B v(hmc_encode_term a))(RelativeFOL.eval D I B v(hmc_encode_term c))
     <-> RelativeR.J B(mem (hs_term_denote model v a)(hs_term_denote model v c))).
   rewrite(term_at v a wa),(term_at v c wc);apply cmp.
 - apply andb_true_iff in ok as [wp wq];cbn;rewrite <-(ih wp),<-(jh wq);reflexivity.
 - cbn;rewrite <-(ih ok);reflexivity.
 - cbn;apply FirstOrderModel.all_ext;intro x;apply ih,ok.
Qed.
Lemma named (cmp:compares) p v:formula_wf TH p=true ->
 (truth D I B v(hmc_name_free p) <-> RelativeRecovery.interpret B model (hmc_constant_valuation I) p).
Proof.
 intro ok;unfold hmc_name_free,truth;rewrite RelativeFOL.subst;apply(read cmp p ok).
Qed.
End Models.

Definition saturation(b:bool):hmc_formula:=
 let a:=Core.atom b(FOLBridgeSyntax.h_vec2 (Core.var 1)(Core.var 0)) in
 let arr:=Core.bin (ops:=Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.Impl in
 let all:=Core.quant (ops:=Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All in
 all(all(arr(arr(arr a Core.falsity)Core.falsity)a)).
Lemma bounded_bot {ff} n (p:@Core.form hmc_functions h_fol_predicates Core.FragmentSyntax.frag_operators ff):
 Bounded.bounded n p -> Bounded.bounded n(SyntacticOps.falsity_to_pred p).
Proof. intros old;induction old;cbn;constructor;auto. intros t absurd;inversion absurd. Qed.
Section Closure.
Variable D:Type.
Variable I:@FragmentCore.interp hmc_functions h_fol_predicates D.
Variable B:Prop.
Local Abbreviation sat:=(truth D I B).
Lemma capture n (p:hmc_formula) rho tau :
 sat rho(Bounded.capture (ops:=Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p)->
 sat(h_fol_prefix n tau rho)p.
Proof. revert rho;induction n;intros rho H;[exact H|apply IHn,H]. Qed.
Lemma close p rho tau:sat rho(hmc_close p)->sat tau p.
Proof.
 unfold hmc_close,Bounded.close;destruct(Bounded.find_bounded p)as [n fits].
 intros h;pose proof(capture n p rho tau h)as seen.
 eapply FragmentFacts.bound_ext;[apply bounded_bot,fits| |exact seen].
 intros k hk;symmetry;apply h_fol_prefix_lt,hk.
Qed.
Lemma close_intro p:(forall v,sat v p)->forall rho,sat rho(hmc_close p).
Proof.
 intros all;unfold hmc_close,Bounded.close;destruct(Bounded.find_bounded p)as [n fits];cbn;clear fits.
 induction n;intro v;[apply all|intro x;apply IHn].
Qed.
End Closure.
