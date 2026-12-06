(** Actual EABase rule and the Hilbert proof induction, using the original tags. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Hilbert Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit RelativeCardProduct RelativeCardPower RelativeCardOrder RelativeCardImage RelativeCardBase RelativeCardAtoms RelativeCardAxioms RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardSchemeMatrix RelativeCardLogical.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation df := (RelativeCardMaps.definable B M).
Local Abbreviation iso := (RelativeCardMaps.iso B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation tm := (hs_term_denote M).
Variables l r:X.
Variable cl:core l. Variable cr:core r. Variable apart:E l r->B.
Local Abbreviation ext := (hs_extend M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation atom := (RelativeCardSchemeTruth.atom B M l r).
Local Abbreviation rel := (RelativeCardSchemeTruth.relation B M).
Local Abbreviation get := (RelativeCardSchemeTerms.total B M hm l r cl cr).
Local Abbreviation cref := (RelativeCardIdentity.reflexive B M hm).
Local Abbreviation inside := (RelativeCardSchemeTerms.in_core B M hm l r cl cr).
Local Abbreviation inv := (RelativeCardCompose.inverse B M hm).
Local Abbreviation comp := (RelativeCardCompose.compose B M hm).
Local Abbreviation extended := (RelativeCardSchemeTerms.extended B M).
Local Abbreviation sem_sub := (RelativeCardSchemeTruth.substitution B M hm l r cl cr apart).
Local Abbreviation ren_sem := (RelativeCardSchemeTruth.renaming B M hm l r cl cr apart).
Local Abbreviation agree := (RelativeCardSchemeTerms.agrees B M l r).
Local Abbreviation stable := (RelativeCardSchemeTruth.stable B M l r).

Lemma base_ren f i a b:option_map (ren f)(ea_base_formula i a b)=ea_base_formula i(ren_term f a)(ren_term f b).
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];reflexivity. Qed.
Lemma base_bound i a b p (h:ea_base_formula i a b=Some p):bounded p.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];try discriminate;injection h;intros <-;
 unfold Iff,And,Or,le;repeat constructor. Qed.
Lemma base i a b p v (vv:valid v)(wf:formula_wf TEA p=true)(h:ea_base_formula i a b=Some p):holds v p.
Proof.
 pose(g:=fun i=>S(S i)). pose(w:=ext l(ext r v)). assert(vw:valid w) by exact(extended _ l cl (extended _ r cr vv)).
 assert(shift:ea_base_formula i(ren_term g a)(ren_term g b)=Some(ren g p)) by (rewrite <-base_ren,h;reflexivity).
 apply(proj1(ren_sem p g w v vw vv(fun i=>cref(v i)(vv i)))).
 apply(proj1(RelativeCardSchemeMatrix.bounded_matrix B M hm l r cl cr apart(ren g p)(base_bound _ _ _ _ shift)
 ltac:(now rewrite formula_wf_ren)(Var 0)(Var 1)w vw eq_refl eq_refl)).
 exact(RelativeCardAxioms.base B M hm (Var 0)(Var 1)w cl cr apart vw i _ _ _ shift).
Qed.
Definition induction_instances := forall p,delta0b TEA p=true -> forall v,valid v -> holds v(induction_formula p).
Theorem from_induction (ind:induction_instances) p (pr:Provable TEA p):forall v,valid v -> holds v p.
Proof.
 induction pr as [tag p accepted|p q impl hi premise hj|p proof ih].
 - intros v vv. pose proof(@accepted_axiom_language TEA tag p accepted)as wf.
   unfold axiom_formula in accepted. destruct(raw_axiom TEA tag)as [q|]eqn:raw;[|discriminate].
   apply guard_some in accepted as [_ ->].
   destruct tag as [p1 p2|p1 p2 p3|p1 p2|p1 p2|p1|p1 t|t|a b c|f a b|f a b c d|f a b|f a b c d|f a b c d e g|i a b|p1| | | |];cbn [raw_axiom is_ea is_h is_hfinite] in raw;
   try discriminate;try (injection raw;clear raw;intros <-).
   + intros one _;exact one.
   + intros f g h;apply f;[exact h|apply g,h].
   + intros cp hq;apply stable;intro np;exact(cp np hq).
   + intros all every x cx;exact(all x cx(every x cx)).
   + intros hp x cx. apply(proj2(ren_sem p1 S (ext x v)v(extended v x cx vv)vv (fun i=>cref(v i)(vv i)))),hp.
   + exact(RelativeCardLogical.instantiate B M hm l r cl cr apart v p1 t vv).
   + exact(RelativeCardLogical.eq_refl B M hm l r cl cr v t vv).
   + exact(RelativeCardLogical.euclid B M hm l r cl cr apart v a b c vv).
   + intro ab;exact(RelativeCardLogical.paired_sub B M hm l r cl cr apart v a b a b (Fn1 f(Var 0))vv ab ab).
   + intros ab cd;exact(RelativeCardLogical.paired_sub B M hm l r cl cr apart v a b c d (Fn2 f(Var 0)(Var 1))vv ab cd).
   + intros _. apply RelativeCardLogical.iff_view;reflexivity.
   + exact(RelativeCardLogical.rel2 B M hm l r cl cr apart v f a b c d vv).
   + intros _ _ _. apply RelativeCardLogical.iff_view;reflexivity.
   + exact(base i a b p v vv wf raw).
   + apply guard_some in raw as [ok same]. subst p. apply ind;[exact ok|exact vv].
 - intros v vv;exact(hi v vv(hj v vv)).
 - intros v vv x cx;apply ih,extended;assumption.
Qed.
End Objects.
Print Assumptions base.
Print Assumptions from_induction.
