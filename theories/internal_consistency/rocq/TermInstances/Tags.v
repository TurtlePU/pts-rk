(** The two instantiations of the literal Hw law. The older argument is
    shifted under the surviving binder and discharged by the second step. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Syntax Theories HilbertSubstitution.
Module H:=Hw.Syntax.
Module T:=Hw.Theories.
Definition law hierarchy := if hierarchy:bool then T.hierarchy_formula else T.extensionality_formula.
Definition base k := law k (H.Var 0)(H.Var 1).
Definition closed k := H.All(H.All(base k)).
Definition inner k b := law k (H.Var 0)(H.ren_term S b).
Lemma maps k s a b : H.subst s(law k a b)=law k(H.subst_term s a)(H.subst_term s b).
Proof. destruct k;[apply HilbertSubstitution.h_subst_hierarchy|apply HilbertSubstitution.h_subst_extensionality]. Qed.
Lemma first k b : H.subst0 b(H.All(base k))=H.All(inner k b).
Proof. unfold H.subst0,base,inner;cbn [H.subst];now rewrite maps. Qed.
Lemma second k a b : H.subst0 a(inner k b)=law k a b.
Proof.
 unfold H.subst0,inner;rewrite maps,H.subst_term_ren.
 change(law k a(H.subst_term H.Var b)=law k a b);now rewrite H.subst_term_id.
Qed.
Lemma language t:T.term_wf T.THFinite t=T.term_wf T.TH t.
Proof. induction t;cbn;congruence. Qed.
Lemma formed k a b : T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
 T.formula_wf T.THFinite(law k a b)=true.
Proof.
 intros A B;destruct k;cbn [law T.hierarchy_formula T.extensionality_formula T.subset H.Iff H.And H.Ex
  T.mem T.vh H.ren_term T.formula_wf T.term_wf];rewrite ?T.term_wf_ren,?T.term_wf_ren,?language,A,B;reflexivity.
Qed.
Definition tag k a b := if k:bool then T.HV a b else T.HExt a b.
Lemma actual k a b p (ok:T.axiom_formula T.THFinite(tag k a b)=Some p):
 T.term_wf T.TH a=true /\ T.term_wf T.TH b=true /\ p=law k a b.
Proof.
 unfold T.axiom_formula in ok;destruct k;cbn [tag T.raw_axiom T.is_h T.guard] in ok;
 apply T.guard_some in ok as [lang eqp];subst;repeat split;try reflexivity;
 cbn [T.hierarchy_formula T.extensionality_formula T.mem T.vh T.formula_wf T.term_wf H.Iff H.And H.Ex] in lang;
 repeat rewrite andb_true_iff in lang;rewrite <-language;tauto.
Qed.
Lemma checks k a b (A:T.term_wf T.TH a=true)(B:T.term_wf T.TH b=true):
 T.axiom_formula T.THFinite(T.LInstantiate (H.All(base k)) b)=
   Some(H.Imp(closed k)(H.All(inner k b))) /\
 T.axiom_formula T.THFinite(T.LInstantiate (inner k b) a)=
   Some(H.Imp(H.All(inner k b))(law k a b)).
Proof.
 assert(i:T.formula_wf T.THFinite(inner k b)=true).
 { apply formed;[reflexivity|now rewrite T.term_wf_ren]. }
 assert(o:T.formula_wf T.THFinite(base k)=true)by(apply formed;reflexivity).
 unfold T.axiom_formula;cbn [T.raw_axiom];rewrite first,second.
 cbn [T.formula_wf];rewrite i,o,(formed _ _ _ A B);split;reflexivity.
Qed.
Print Assumptions checks.
Print Assumptions actual.
