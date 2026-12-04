(** The original logical tags on the decoded finite structure. DNE in LC
    is obtained by finite search; there is no ambient classical axiom. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories HSetoidSemantics.
From ModelPacking Require Reflection.
From LogicalReplay Require Import Finite.
Local Abbreviation source b := (hs_formula_denote (model b)).
Local Abbreviation tm b := (hs_term_denote (model b)).
Lemma decide b p : forall rho, {source b rho p}+{~source b rho p}.
Proof.
 induction p as [s t|c s|c s t|c s t z|p a q d|p a|p a];intro rho.
 - apply Nat.eq_dec.
 - right;easy.
 - destruct c;[|right;easy].
   destruct(test (b 1)(b 2)(val(tm b rho s))(val(tm b rho t)))eqn:E.
   + left;now apply test_spec.
   + right;intro yes;apply test_spec in yes;congruence.
 - right;easy.
 - destruct(a rho),(d rho);cbn [hs_formula_denote];tauto.
 - destruct(a rho);cbn [hs_formula_denote];tauto.
 - set (P:=fun i=>forall fit:i<=b 0,source b(hs_extend (model b)(at_ b i fit)rho)p).
   assert (decision:forall i,{P i}+{~P i}).
   { intro i;unfold P. destruct (Compare_dec.le_dec i (b 0)) as [fit|over].
     - destruct(a(hs_extend (model b)(at_ b i fit)rho)) as [ok|no].
       + left;intro other;replace other with fit by apply Peano_dec.le_unique;exact ok.
       + right;intro all;apply no,all.
     - left;contradiction. }
   destruct(Reflection.search P decision (b 0))as[all|no].
   + left;intros [i fit];exact(all i fit fit).
   + right;destruct no as [i [fit lacks]];intros all;apply lacks;intro paid;apply all.
Defined.

Definition user (tag:axiom_tag) : bool :=
 match tag with HExt _ _|HSep _ _|HV _ _|HNumeral _=>true|_=>false end.

Theorem valid b tag p (logic:user tag=false) (accepted:axiom_formula THFinite tag=Some p) :
 forall rho,source b rho p.
Proof.
 intros rho. unfold axiom_formula in accepted.
 destruct(raw_axiom THFinite tag)as[line|]eqn:raw;[|discriminate].
 apply guard_some in accepted as [_ ->].
 destruct tag;cbn [raw_axiom guard is_h is_hfinite is_ea andb] in raw;
 try discriminate;inversion raw;subst.
 - cbn [hs_formula_denote];tauto.
 - cbn [hs_formula_denote];tauto.
 - cbn [hs_formula_denote];destruct(decide b p0 rho);tauto.
 - intros h d x;exact(h x (d x)).
 - intros h x;apply(proj2(hs_formula_denote_ren (model b) _ S _));exact h.
 - intro all;unfold Syntax.subst0;apply(proj2(hs_formula_denote_subst (model b) _ _ _)).
   eapply hs_formula_denote_ext;[|apply all]. intros [|i];reflexivity.
 - reflexivity.
 - cbn [hs_formula_denote hs_equality];congruence.
 - destruct f;[|intro h;reflexivity].
   change(val(tm b rho a)=val(tm b rho b0) -> image b(val(tm b rho a))=image b(val(tm b rho b0))).
   intro h;now rewrite h.
 - intros ha hb;reflexivity.
 - cbn [Syntax.Iff Syntax.And hs_formula_denote];tauto.
 - intros eq1 eq2. change(val(tm b rho a)=val(tm b rho b0))in eq1.
   change(val(tm b rho c)=val(tm b rho d))in eq2.
   destruct r;cbn [Syntax.Iff Syntax.And hs_formula_denote model hs_membership];
     rewrite ?eq1,?eq2;tauto.
 - cbn [Syntax.Iff Syntax.And hs_formula_denote];tauto.
Qed.
Print Assumptions decide.
Print Assumptions valid.
