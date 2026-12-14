(** Transport the original Hilbert cut-sum certificate to the selected
    cardinal. The two ordinal inputs may differ. *)
From Hw Require Import Theories Syntax Hilbert SuperexponentialCut EAInterpretation
 HSetoidSemantics HOrdinalSuperexponential.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardZero RelativeCardCompose RelativeCardIdentity
 RelativeCardOrdinals RelativeCardValues RelativeCardTerms RelativeCardSchemeTerms
 RelativeCardSchemeTruth RelativeCardSchemeMatrix RelativeCardSchemeCut RelativeCardHilbert
 RelativeSumCone.
Unset Implicit Arguments.

Definition certificate := Provable TEA
 (Imp (superexp_cut_formula (Var 0))
   (Imp (superexp_cut_formula (Var 1)) (double_superexp_cut_formula (add (Var 0)(Var 1))))).

Section Guard.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation ext := (hs_extend M).
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Local Abbreviation full := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation cref := (RelativeCardIdentity.reflexive B M hm).
Local Abbreviation ref := (RelativeHLogic.refl B M hm).
Local Abbreviation repr := (RelativeSumCone.represented B M l r).
Definition constant (t:term) (_:nat) := t.

Lemma at_term F (formula_at:forall s,subst s (F (Var 0))=F(s 0)) v w t
 (vv:valid v)(vw:valid w)(values:forall i z,calc v t z -> eqc z (w i)):
 holds v (F t) <-> holds w (F(Var 0)).
Proof.
 change (holds v (F (constant t 0)) <-> holds w (F(Var 0))).
 rewrite <-(formula_at (constant t)).
 apply(RelativeCardSchemeTruth.substitution B M hm l r cl cr apart);assumption.
Qed.

Theorem guarded (tower:hse_tower_certificates)(proof:certificate) a b c
 (na:N a)(nb:N b)(cc:core c)(row:repr a b c) v (vv:valid v)(here:v 0=c):
 holds v (double_superexp_cut_formula (Var 0)).
Proof.
 apply RelativeCardSchemeTruth.stable;intro deny;apply row;intros[p [cp [sum cp_eq]]].
 pose(w:=ext a(fun _=>b)).
 assert(vw:valid w)by(intros[|i];[exact(full a na)|exact(full b nb)]).
 pose proof(RelativeCardHilbert.sound B M hm l r cl cr apart _ proof w vw)as law.
 assert(left:holds w (superexp_cut_formula (Var 0)))
   by(exact(RelativeCardSchemeCut.single B M hm l r cl cr apart tower w vw na)).
 assert(right:holds w (superexp_cut_formula (Var 1))).
 { assert(slot:forall i:nat,forall z,calc w (Var 1) z->eqc z b).
   { intros i z bz. exact(RelativeCardCompose.inverse B M hm b z (full b nb)
      (RelativeCardSchemeTerms.in_core B M hm l r cl cr w (Var 1) z vw bz)
      (RelativeCardIdentity.from_equality B M hm b z (full b nb) bz)). }
   apply(proj2(at_term superexp_cut_formula (fun s=>superexp_cut_formula_subst s (Var 0))
       w (fun _=>b) (Var 1) vw (fun _=>full b nb) slot)).
   exact(RelativeCardSchemeCut.single B M hm l r cl cr apart tower (fun _=>b)(fun _=>full b nb)nb). }
 pose(t:=add(Var 0)(Var 1)).
 assert(hit:calc w t p)by(apply RelativeR.unit;exists a,b;split;[apply ref|split;[apply ref|exact sum]]).
 assert(values:forall i:nat,forall z,calc w t z -> eqc z c).
 { intros i z hz. pose proof(RelativeCardSchemeTerms.in_core B M hm l r cl cr w t z vw hz)as cz.
   apply(RelativeCardCompose.compose B M hm z p c cz cc).
   - apply RelativeCardIdentity.from_equality;[exact hm|exact cz|].
     apply(RelativeCardSchemeMatrix.unique B M hm l r t w z p hz hit).
   - exact(RelativeCardCompose.inverse B M hm c p cc cp cp_eq). }
 pose proof(proj1(at_term double_superexp_cut_formula
    (fun s=>double_superexp_cut_subst s (Var 0)) w (fun _=>c) t vw (fun _=>cc) values)
    (law left right))as cut.
 apply deny.
 assert(id:ren (fun _=>0)(double_superexp_cut_formula(Var 0))=double_superexp_cut_formula(Var 0)).
 { rewrite ren_as_subst,double_superexp_cut_subst;reflexivity. }
 rewrite <-id.
 apply(proj2(RelativeCardSchemeTruth.renaming B M hm l r cl cr apart _ (fun _=>0)
   v (fun _=>c) vv (fun _=>cc) (fun _=>eq_rect_r (fun x=>eqc x c) (cref c cc) here))).
 exact cut.
Qed.
End Guard.
Print Assumptions guarded.
