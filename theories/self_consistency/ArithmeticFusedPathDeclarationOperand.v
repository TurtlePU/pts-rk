(** At the selected index of a reached captured variable, its physical
    classifier read is the actual weakened operand classifier. This
    covers arbitrary classifiers and symbolic retained depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedPathDeclarationGap ArithmeticFusedPathDeclarationSelected ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicFreshLookup ArithmeticCapturedBinderRows ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening
 ArithmeticSelectedDeclarationTransport ArithmeticTypedSourcePackets ArithmeticNormalReadIdentity ArithmeticNormalOffsetTransfer ArithmeticFactTransport ArithmeticParallelPassObservation ArithmeticDiscreteOrder ArithmeticCallBounds.
Module ArithmeticFusedPathDeclarationOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let rest:=constr:(and_right _ _ _ h) in field rest].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Definition normal G F n j a V (m:derives G(ArithmeticTypingOffsetSetup.conditions F))
 (source:derives G(norm(ArithmeticSelectedDeclarationTransport.source F)n a))
 (scope:derives G(ArithmeticTypingOffsetOrigin.type_scope F n a))(fit:derives G(Le j(U.source_bound(O.substitutions F))))(weakened:derives G(off F Zero j a V)):
 derives G(norm(dst F Zero Zero)(Add n j)V).
Proof.
 pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ m).
 eapply (ArithmeticNormalOffsetTransfer.construct G true (U.coherence(O.substitutions F))(U.source_bound(O.substitutions F))
 (U.source_table(O.substitutions F))(O.src_bound F)(O.src_original F)(O.src_bound F)(O.src_aux F)
 (O.out_bound F)(O.out_original F)(O.out_aux_bound F)(O.out_aux F)n Zero j a V);
 [exact (U.coherence_conditions _ _ ms)|exact (ArithmeticTypingOffsetModels.input_original _ _ m)|exact (ArithmeticTypingOffsetSetup.source_original _ _ m)|
 exact (ArithmeticTypingOffsetModels.source_input_bound _ _ m)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)|
 exact (ArithmeticTypingOffsetModels.target_original _ _ m)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ m)|
 exact (U.offset_capacity _ _ ms)|exact (U.offset_scope_capacity _ _ ms)|exact (ArithmeticTypingOffsetSetup.normal_syntax_capacity _ _ m)|
 exact (ArithmeticTypingOffsetSetup.normal_auxiliary_capacity _ _ m)|apply zero|exact scope|exact source|exact fit|exact weakened].
Qed.

Definition at_point G Q F T A budget r n j C D u V X x h y (ready:derives G(cfg Q F T A budget r))
 (incl:derives G(inc Q(dst F T A)))(age:derives G(depth(r 0)j n))(entry:derives G(pt Q F r n j C D u V))
 (tracked:derives G(ArithmeticFusedPathDeclarationSelected.tracked Q F(r 3)j C))(lk:derives G(get Q C j X))(op:derives G(row Q n j u X x h y)):
 derives G(typed(dst F T A)n D u y).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(first:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ entry))).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ tracked lk).
 pose(scope:=ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ ready).
 pose(b:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;j;X]1 lk)).
 pose(limit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready b)).
 pose(eq:=ArithmeticFusedPathDeclarationGap.cancel G F(r 0)j(r 3)V X(syntax_bound Q)(syntax_table Q)u x
 m (original_model _ _ (and_left _ _ _ ready)) limit scope first last (and_left _ _ _ op)).
 pose(nf0:=normal G F(r 0)j(r 3)V m (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ orig)))scope (ArithmeticCallBounds.forget_successor _ _ _ limit)first).
 assert(nf:derives G(norm(dst F T A)n V)) by (eapply ArithmeticFactTransport.transport;[|exact nf0];eqs).
 pose(rr:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ incl op).
 assert(read0:derives G(ArithmeticTypedSourcePackets.read(dst F T A)n V h y)) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ rr)];eqs).
 pose(end0:=ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ n V h y (normal_model _ _ (and_left _ _ _ (and_right _ _ _ ready)))nf read0).
 pose(value:=and_right _ _ _ (and_right _ _ _ entry)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ value)];eqs|exact (and_right _ _ _ value)].
Qed.

Theorem selected G Q F T A budget r p q root D0 s D X x h y
 (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(dst F T A)))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)D0(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(hit:derives G(path Q p q(vertex root D0)s D))(formed:derives G(wf(dst F T A)(s 0)D))
 (lk:derives G(get Q(s 1)(s 2)X))(op:derives G(row Q(s 0)(s 2)(s 3)X x h y)):
 derives G(typed(dst F T A)(s 0)D(s 3)y).
Proof.
 pose (at0:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base hit).
 pose (mark:=ArithmeticFusedPathDeclarationSelected.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready zero_cut root_ctx hit).
 pose(ev:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ at0))formed).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact ev|].
 intros J f V move pt0;rewrite ArithmeticProjectedBinderWeakening.typed_ren.
 pose proof(move _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(move _ at0) as pp;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in pp.
 pose proof(move _ mark) as mm;rewrite ArithmeticFusedPathDeclarationSelected.tracked_ren in mm.
 pose proof(move _ lk) as pre;rewrite fact_rename in pre.
 pose proof(move _ op) as obs;rewrite ArithmeticCapturedBinderRows.row_ren in obs.
 exact (at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rr ii (and_left _ _ _ pp) pt0 mm pre obs).
Qed.
End ArithmeticFusedPathDeclarationOperand.
Print Assumptions ArithmeticFusedPathDeclarationOperand.selected.
