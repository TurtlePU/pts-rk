(** A retained lambda contributes its original annotation to the declaration
    map. Well-formedness of the extended target supplies well-formedness of
    its parent, which unlocks the parent operand and its earlier lookups. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceLeafPackets ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetDeclaration
 ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicDeclarationSite ArithmeticFusedSymbolicSortedChildren
 ArithmeticFusedSymbolicDomainPremise ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicSite
 ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicTargetWindow ArithmeticCapturedBinderRows
 ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticDiscreteOrder ArithmeticArgumentPruning.
Module ArithmeticFusedPathDeclarationStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation fields:=ArithmeticFusedSymbolicOffsetSite.fields. Local Abbreviation mapped:=ArithmeticFusedSymbolicDeclarationMap.mapped.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation st:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.point. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let rest:=constr:(and_right _ _ _ h) in field rest].

Definition guarded Q F n j C D u:=Imp (wf (dst F Zero Zero)n D)(mapped Q F n j u C D).
Lemma guarded_ren Q F n j C D u f:
 rename_formula f(guarded Q F n j C D u)=guarded (rename_parameters f Q)(Oren f F)(rn f n)(rn f j)(rn f C)(rn f D)(rn f u).
Proof. unfold guarded,wf;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticFusedSymbolicDeclarationMap.mapped_ren;reflexivity. Qed.
Lemma guarded_sub Q F n j C D u f:
 subst_formula f(guarded Q F n j C D u)=guarded (subst_parameters f Q)(ArithmeticTypingOffsetParameters.subst_parameters f F)
 (subst_term f n)(subst_term f j)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold guarded,wf,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticFusedSymbolicDeclarationMap.mapped_sub;reflexivity. Qed.
Lemma bounded_guarded Q F n j C D u:bounded(guarded Q F n j C D u).
Proof. apply bounded_imp;[apply fact_bounded|apply ArithmeticFusedSymbolicDeclarationMap.bounded_map]. Qed.

Definition with_parent G Q F T A budget r n j C D u a b x h y g
 (ready:derives G(cfg Q F T A budget r))(prior:derives G(site Q F r n j C D u))
 (line:derives G(fields Q n j C D u a b x h y))(decl:derives G(ty Q (Succ n) C a g))
 (formed:derives G(wf (dst F T A)n D))(maps:derives G(guarded Q F n j C D u)):
 derives G(mapped Q F(Succ n)(Succ j)y(ext C a)(ext D b)).
Proof.
 pose (ev:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ prior))formed).
 pose (old:=imp_elim _ _ _ maps formed).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact ev|].
 intros J f V move pt;rewrite ArithmeticFusedSymbolicDeclarationMap.mapped_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ prior) as pp;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in pp.
 pose proof(move _ line) as ll;rewrite ArithmeticFusedSymbolicOffsetSite.fields_ren in ll.
 pose proof(move _ decl) as dd;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in dd.
 pose proof(move _ old) as mm;rewrite ArithmeticFusedSymbolicDeclarationMap.mapped_ren in mm.
 eapply ArithmeticFusedSymbolicDeclarationSite.extension;[exact rr|exact (and_left _ _ _ pp)|exact pt|exact ll|exact dd|exact mm].
Qed.

Definition extend G Q F T A budget r n j C D u a b x h y g
 (ready:derives G(cfg Q F T A budget r))(prior:derives G(site Q F r n j C D u))
 (line:derives G(fields Q n j C D u a b x h y))(decl:derives G(ty Q (Succ n) C a g))
 (maps:derives G(guarded Q F n j C D u)):
 derives G(guarded Q F(Succ n)(Succ j)(ext C a)(ext D b)y).
Proof.
 apply imp_intro.
 eapply (ArithmeticFusedSymbolicOffsetDeclaration.open0 _ (dst F T A)n D b);[apply under;field ready|apply here|].
 intros J f c cv move formed _ _;rewrite ArithmeticFusedSymbolicDeclarationMap.mapped_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (with_parent J (rename_parameters f Q)(Oren f F)(rn f T)(rn f A)(rn f budget)(ren f r)
 (rn f n)(rn f j)(rn f C)(rn f D)(rn f u)(rn f a)(rn f b)(rn f x)(rn f h)(rn f y)(rn f g)).
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply move,under;exact ready.
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.site_ren;apply move,under;exact prior.
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.fields_ren;apply move,under;exact line.
 - pose proof(move _ (under _ _ _ decl)) as d;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in d;exact d.
 - exact formed.
 - rewrite <-guarded_ren;apply move,under;exact maps.
Qed.

Definition recorded G Q F T A budget r n j C D u a b x h y g
 (ready:derives G(cfg Q F T A budget r))(prior:derives G(site Q F r n j C D u))(maps:derives G(guarded Q F n j C D u))
 (n1:derives G(Le(Succ n)(normal_bound Q)))(c1:derives G(Le(ext C a)(normal_bound Q)))
 (shift:derives G(fact(syntax_table Q)(Succ(syntax_bound Q)) Shift [Zero;u;y]))
 (obs:derives G(row Q n j u a x h b))(decl:derives G(ty Q(Succ n) C a g)):
 derives G(guarded Q F(Succ n)(Succ j)(ext C a)(ext D b)y).
Proof.
 eapply (extend G Q F T A budget r n j C D u a b x h y g);[exact ready|exact prior| |exact decl|exact maps].
 apply and_intro;[exact n1|apply and_intro;[exact c1|apply and_intro;[|apply and_intro;assumption]]].
 eapply ArithmeticFusedSymbolicSortedChildren.extend_window;[field prior|].
 exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[n;x;h;b]3 (and_right _ _ _ obs))).
Qed.

Definition annotation G Q F T A budget r p q s D a v g
 (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))(old:derives G(st Q p q s))(step:derives G(edge Q p q s a v))
 (prior:derives G(site Q F r(s 0)(s 2)(s 1)D(s 3)))(maps:derives G(guarded Q F(s 0)(s 2)(s 1)D(s 3)))
 (decl:derives G(ty Q(Succ(s 0))(s 1)a g)):
 derives G(guarded Q F(Succ(s 0))(Succ(s 2))(ext(s 1)a)(ext D(v 17))(v 3)).
Proof.
 pose (link:=and_right _ _ _ step). pose (bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ step)).
 assert (n:derives G(Eq(v 0)(Succ(s 0)))) by field link.
 assert (c:derives G(Eq(v 1)(ext(s 1)a))) by field link.
 assert (bn:derives G(Le(Succ(s 0))(normal_bound Q))) by (eapply left_equality;[exact n|field bounds]).
 assert (bc:derives G(Le(ext(s 1)a)(normal_bound Q))) by (eapply left_equality;[exact c|field bounds]).
 assert (sh:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Shift [Zero;s 3;v 3])) by field link.
 eapply (ArithmeticFusedSymbolicDomainPremise.observed G Q p true (s 0)(s 2)(s 3)(s 4)a(v 4)(s 6)(s 7)(s 8)(v 17)(v 8)(s 12)(s 13));
 [field ready|apply and_intro;[exact fr|field old]|field link|field link|].
 intros J f raw script L move cel _;rewrite guarded_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (recorded J (rename_parameters f Q)(Oren f F)(rn f T)(rn f A)(rn f budget)(ren f r)
 (rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f(s 3))(rn f a)(rn f(v 17))raw script(rn f(v 3))(rn f g)).
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply move;exact ready.
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.site_ren;apply move;exact prior.
 - rewrite <-guarded_ren;apply move;exact maps.
 - exact (move _ bn).
 - pose proof(move _ bc) as b;cbn [rename_formula] in b;rewrite ArithmeticBinaryConstructors.binary_rename in b;exact b.
 - pose proof(move _ sh) as op;rewrite fact_rename in op;exact op.
 - exact (and_left _ _ _ (and_right _ _ _ cel)).
 - pose proof(move _ decl) as d;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in d;exact d.
Qed.

Definition edge_map G Q F T A budget r p q s D a v
 (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))(old:derives G(st Q p q s))(step:derives G(edge Q p q s a v))
 (prior:derives G(site Q F r(s 0)(s 2)(s 1)D(s 3)))(maps:derives G(guarded Q F(s 0)(s 2)(s 1)D(s 3))):
 derives G(guarded Q F(Succ(s 0))(Succ(s 2))(ext(s 1)a)(ext D(v 17))(v 3)).
Proof.
 eapply (ArithmeticFusedSymbolicDomainPremise.selected G Q s p q a v);[field ready|exact old|exact (and_right _ _ _ step)|].
 intros J f grade move d;rewrite guarded_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (annotation J (rename_parameters f Q)(Oren f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)
 (ren f s)(rn f D)(rn f a)(ren f v)(unary TSort grade)).
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply move;exact ready.
 - rewrite <-ArithmeticParallelPassObservation.frame_rename;apply move;exact fr.
 - rewrite <-ArithmeticFusedSymbolicSite.state_ren;apply move;exact old.
 - rewrite <-ArithmeticFusedSymbolicSiteStep.point_ren;apply move;exact step.
 - pose proof(move _ prior) as v0;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in v0;exact v0.
 - pose proof(move _ maps) as m0;rewrite guarded_ren in m0;exact m0.
 - exact (and_left _ _ _ (and_left _ _ _ d)).
Qed.
End ArithmeticFusedPathDeclarationStep.
Print Assumptions ArithmeticFusedPathDeclarationStep.edge_map.
