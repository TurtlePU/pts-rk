(** Direct interpretation of Hw's bounded pair matrix. The left valuation
    holds core cardinals; each right coordinate is a natural ordinal. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax HSetoidSemantics EAInterpretation HOrdinalSuperexponential
 RelationalInterpretation HInterpretation SumInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeMatrix
 RelativeCardCore RelativeCardZero RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness
 RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardLogical RelativeSumCone RelativeSumGuard.
Unset Implicit Arguments.

Section Matrix.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation below := (RelativeCardZero.below B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation repr := (RelativeSumCone.represented B M l r).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation EA v p := (holds v (ea_double_superexp_translation p)).
Local Abbreviation H v p := (reads v (RelativeMatrix.matrix p)).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Definition coordinates k (w v:hs_valuation M) := forall i,i<k ->
 N(v(2*i)) /\ N(v(S(2*i))) /\ repr (v(2*i))(v(S(2*i)))(w i).

Lemma extend k w v x u z (old:coordinates k w v) (nu:N u)(nz:N z)(sum:repr u z x):
 coordinates (S k)(ext x w)(ext u(ext z v)).
Proof.
 intros[|i] hi;[exact(conj nu(conj nz sum))|].
 replace (2*S i) with (S(S(2*i))) by lia. apply old;lia.
Qed.

Definition atomic_agreement := forall p,
 (match p with Imp _ _ | Not _ | All _ => false | _ => true end)=true ->
 forall k w v,formula_wf TPred p=true -> scoped k p=true -> valid w -> coordinates k w v ->
 (EA w p <-> H v (sum_matrix p)).

Theorem correspondence (tower:hse_tower_certificates)(proof:RelativeSumGuard.certificate)
 (atoms:atomic_agreement) p (bd:bounded p):forall k w v,
 formula_wf TPred p=true -> scoped k p=true -> valid w -> coordinates k w v ->
 (EA w p <-> H v (sum_matrix p)).
Proof.
 induction bd as[a b|f a|f a b|f a b c|p bp ih|p q bp ih bq jh|t p fresh bp ih];
   intros k w v wf sc vw fit.
 1-4: eapply atoms;[reflexivity|exact wf|exact sc|exact vw|exact fit].
 - change ((EA w p->B)<->(H v (sum_matrix p)->B)). now rewrite(ih k w v wf sc vw fit).
 - apply andb_true_iff in wf as[wp wq];apply andb_true_iff in sc as[sp sq].
   change ((EA w p->EA w q)<->(H v (sum_matrix p)->H v (sum_matrix q))).
   now rewrite(ih k w v wp sp vw fit),(jh k w v wq sq vw fit).
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[[_ _] wt] wp].
   destruct(predicate_term_is_variable t wt)as[[|j] ->];[discriminate|].
   cbn[scoped scoped_term]in sc;repeat rewrite andb_true_iff in sc;destruct sc as[[_ sj] sp].
   apply Nat.ltb_lt in sj. destruct(fit j ltac:(lia))as[na [nb cap]].
   pose(bound:=Rel2 0 (Var 0)(Var(S j))).
   pose(component:=Rel2 0 (Var 0)(Var(2*S j))).
   change ((forall x,core x->holds(ext x w)double_superexp_cut_template->
               EA(ext x w)bound->EA(ext x w)p) <->
      forall z,H(ext z v)component -> forall u,H(ext u(ext z v))component ->
               H(ext u(ext z v))(sum_matrix p)).
   assert(lhs:forall x,core x->EA(ext x w)bound <-> below x (w j)).
   { intros x cx. apply(RelativeCardLogical.at_values B M hm l r cl cr apart true (ext x w)
      (RelativeCardSchemeTerms.extended B M w x cx vw) (Var 0)(Var(S j)) x (w j));
      apply RelativeHLogic.refl,hm. }
   assert(rhs2:forall z,H(ext z v)component <-> ord z (v(S(2*j)))).
   { intro z;unfold component;replace (2*S j) with (S(S(2*j))) by lia;apply RelativeHLogic.alternative. }
   assert(rhs1:forall u z,H(ext u(ext z v))component <-> ord u (v(2*j))).
   { intros u z;unfold component;replace (2*S j) with (S(S(2*j))) by lia;apply RelativeHLogic.alternative. }
   split.
   + intros all z zb u ua;apply rhs2 in zb;apply rhs1 in ua.
     pose proof(RelativeCardOrdinalWitness.segment_natural B M hm u _ na ua)as nu.
     pose proof(RelativeCardOrdinalWitness.segment_natural B M hm z _ nb zb)as nz.
     apply RelativeHLogic.stable;intro deny.
     apply(RelativeSumCone.subpair B M hm l r cl cr _ _ (w j) u z na nb (vw j) cap ua zb).
     intros[x [cx [low row]]].
     pose proof(RelativeCardSchemeTerms.extended B M w x cx vw)as vx.
     apply deny,(proj1(ih(S k)(ext x w)(ext u(ext z v))wp sp vx (extend k w v x u z fit nu nz row))),all.
     * exact cx.
     * exact(RelativeSumGuard.guarded B M hm l r cl cr apart tower proof u z x nu nz cx row _ vx eq_refl).
     * apply(lhs x cx),low.
   + intros all x cx cut xb. apply(lhs x cx)in xb.
     apply RelativeCardSchemeTruth.stable;intro deny.
     apply(RelativeSumCone.coverage B M hm l r cl cr apart _ _ (w j) x na nb (vw j)cx cap xb).
     intros[u [z [nu [nz [ua [zb row]]]]]].
     apply deny,(proj2(ih(S k)(ext x w)(ext u(ext z v))wp sp
        (RelativeCardSchemeTerms.extended B M w x cx vw)(extend k w v x u z fit nu nz row))).
     apply all;[apply rhs2,zb|apply rhs1,ua].
Qed.
End Matrix.
Print Assumptions correspondence.
