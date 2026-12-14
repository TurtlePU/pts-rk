(** The guarded EAInd constructor, at its original formula and original
    simultaneous substitutions, in an answer-relative cardinal reading. *)
From Hw Require Import Theories Syntax TraceFormulas HSetoidSemantics HCardinalBoundedFormulas HCardinalEAModel.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore RelativeCardSets
 RelativeCardOrdinals RelativeCardZero RelativeCardCompose RelativeCardIdentity RelativeCardTerms RelativeCardValues
 RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardSchemeMatrix RelativeCardScheme.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation ext := (hs_extend M).
Variable l r:hs_carrier M.
Variable cl:core l.
Variable cr:core r.
Variable apart:E l r->B.
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation ext_valid := (RelativeCardSchemeTerms.extended B M).
Local Abbreviation mat := (RelativeCardScheme.matrix B M).
Local Abbreviation stable := (RelativeCardSchemeTruth.stable B M l r).
Local Abbreviation sub := (RelativeCardSchemeTruth.substitution B M hm l r cl cr apart).
Local Abbreviation inside := (RelativeCardSchemeTerms.in_core B M hm l r cl cr).
Lemma body p (ok:delta0b TEA p=true) v (vv:valid v)x(cx:core x):
 mat p l r v x <-> holds(ext x v)p.
Proof.
 apply delta0b_correct in ok as[wf bd].
 pose(f:=up_ren (fun n=>S(S n))).
 pose(w:=ext x(ext l(ext r v))).
 assert(vw:valid w)by(exact(ext_valid _ _ cx(ext_valid _ _ cl(ext_valid _ _ cr vv)))).
 unfold RelativeCardScheme.matrix,hcm_induction_body.
 transitivity(holds w (ren f p)).
 - apply RelativeCardSchemeMatrix.bounded_matrix;try assumption;try reflexivity;
    [apply bounded_ren,bd|now rewrite formula_wf_ren].
 - apply RelativeCardSchemeTruth.renaming;try assumption;[apply ext_valid;assumption|].
   intros[|i];apply RelativeCardIdentity.reflexive;try assumption;apply vv.
Qed.
Lemma conjunct v p q : holds v (And p q) <-> holds v p /\ holds v q.
Proof.
 split.
 - intro h;split;[apply(stable p v);intro no;apply h;intros yes _;exact(no yes)|
                  apply(stable q v);intro no;apply h;intros _ yes;exact(no yes)].
 - intros[a b] no;exact(no a b).
Qed.
Theorem instance p (accepted:delta0b TEA p=true) v (vv:valid v) :
 holds v (induction_formula p).
Proof.
 intros premises a ca;apply conjunct in premises as[at_zero after].
 apply(proj1(body p accepted v vv a ca)).
 apply(RelativeCardScheme.hce_induction B M hm p accepted l r v);try assumption.
 - intros e ce empty;apply(proj2(body p accepted v vv e ce)).
   assert(agree:RelativeCardSchemeTerms.agrees B M l r (single zero)v(ext e v)).
   { intros[|i] z row.
    - exact(proj2(RelativeCardZero.empty_equiv B M z e empty)row).
    - exact(RelativeCardIdentity.from_equality B M hm z (v i)(inside v (Var i)z vv row)(RelativeHLogic.sym B M hm (v i)z row)). }
   exact(proj1(sub p (single zero)v(ext e v)vv(ext_valid v e ce vv) agree)at_zero).
 - intros x y cx cy succ px;apply(proj2(body p accepted v vv y cy)).
   apply(stable p (ext y v));intro no;apply succ;intros[s [next iso]].
   pose proof(proj1(body p accepted v vv x cx)px)as hx.
   pose proof(after x cx hx)as following.
   assert(agree:RelativeCardSchemeTerms.agrees B M l r succ_subst (ext x v)(ext y v)).
   { intros[|i] z row.
     - pose proof(inside(ext x v)(succ_subst 0)z(ext_valid v x cx vv)row)as cz.
       apply RelativeHLogic.stable;intro deny;apply row;intros[w [xw wz]].
       pose proof(RelativeCardValues.unary_move B M hm 0 w x z (RelativeHLogic.sym B M hm x w xw)wz)as xz.
       assert(zs:E z s).
       { apply RelativeCardSets.extensional;[exact hm|intro t;exact(iff_trans (xz t)(iff_sym(next t)))]. }
       apply deny;exact(RelativeCardCompose.compose B M hm z s y cz cy (RelativeCardIdentity.from_equality B M hm z s cz zs)iso).
     - exact(RelativeCardIdentity.from_equality B M hm z (v i)
       (inside(ext x v)(Var(S i))z(ext_valid v x cx vv)row)(RelativeHLogic.sym B M hm (v i)z row)). }
   apply no;exact(proj1(sub p succ_subst (ext x v)(ext y v)(ext_valid v x cx vv)(ext_valid v y cy vv)agree)following).
Qed.
Theorem from_guard p q (ax:axiom_formula TEA (EAInd p)=Some q) v (vv:valid v) : holds v q.
Proof.
 destruct(@induction_guard TEA p q ax)as[_ [hp ->]]. apply instance;[apply delta0b_correct;exact hp|exact vv].
Qed.
End Objects.
Print Assumptions body.
Print Assumptions instance.
Print Assumptions from_guard.
