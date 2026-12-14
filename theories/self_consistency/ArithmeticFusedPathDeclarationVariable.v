(** The original variable rule at the physical end of a retained-lambda
    path. The actual substitution clause selects a retained declaration,
    the replacement, or an older root declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer ArithmeticTypingContext ArithmeticTypingOffsetParameters
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableTarget ArithmeticFusedSymbolicLambdaReturn
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicCapturedFrontier ArithmeticCapturedBinderRows ArithmeticSubstitutionVariableCases
 ArithmeticFusedPathDeclarationLookup ArithmeticFusedPathDeclarationOperand ArithmeticFusedPathDeclarationOlderEndpoint
 ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Theorem variable G Q F T A budget r p q root s D C a (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(dst F T A)))
 (pay:derives G(price Q(dst F T A)))(fr:derives G(frame p))(base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))
 (zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))
 (physical:derives G(live Q(dst F T A)p q(vertex root(r 1))s D C))(shape:derives G(Eq(s 4)(unary TVar a))):
 derives G(ty(dst F T A)(s 0)D(s 8)(s 11)).
Proof.
 pose(state:=and_left _ _ _ physical). pose(hit:=and_left _ _ _ (and_right _ _ _ physical)).
 pose(site0:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base hit).
 pose(depth:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ site0)).
 pose(mq:=and_left _ _ _ ready). pose(mz:=and_left _ _ _ (and_right _ _ _ ready)).
 pose(class:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ physical)))).
 pose(formed:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mz)class).
 pose(fields:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state). pose(paid:=ArithmeticTermTowerBounds.increasing 128 G (normal_bound Q)).
 pose(bd:=ArithmeticFusedSymbolicTargetWindow.bound _ _ _ _ (and_left _ _ _ (and_right _ _ _ site0))(and_left _ _ _ (and_right _ _ _ fields))).
 pose(src:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ state)))).
 pose(rows:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(subject:=and_left _ _ _ (and_left _ _ _ rows)). pose(classifier:=and_left _ _ _ (and_right _ _ _ rows)).
 eapply (ArithmeticFusedSymbolicVariableTarget.physical G Q(dst F T A)(s 0)(s 1)(s 2)(s 3)(s 4)a(s 5)(s 6)(s 7)(s 8)D(s 11)mq mz incl pay);
 [eapply transitive;[field fields|exact paid]|exact bd|eapply transitive;[field fields|exact paid]|eapply transitive;[field fields|exact paid]|
 exact depth|exact formed|exact src|exact subject|exact shape|].
 intros J f mode i b move data.
 pose(P:=rename_parameters f Q). pose(H:=O.rename_parameters f F). pose(v:=ren f s).
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ incl)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(move _ fr)as ff;rewrite ArithmeticParallelPassObservation.frame_rename in ff.
 pose proof(move _ base)as bb;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in bb.
 pose proof(move _ root_ctx)as ctx;cbn [rename_formula] in ctx;rewrite ArithmeticBinaryConstructors.binary_rename in ctx.
 pose proof(move _ hit)as hh;rewrite ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticFusedSymbolicSiteGraph.vertex_ren in hh.
 pose proof(move _ formed)as ww;unfold wf in ww;rewrite ArithmeticNormalizedFacts.fact_rename in ww.
 pose proof(move _ classifier)as cls;rewrite ArithmeticCapturedBinderRows.row_ren in cls.
 destruct mode.
 - exact (ArithmeticFusedPathDeclarationLookup.below J P H(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)(rn f(r 1))v(rn f D)i(v 5)(v 9)(v 10)(v 11)
 rr ii ff bb (move _ zero_cut)hh ww (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))cls).
 - exact (ArithmeticFusedPathDeclarationOperand.selected J P H(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)(rn f(r 1))v(rn f D)(v 5)(v 9)(v 10)(v 11)
 rr ii ff bb (move _ zero_cut)ctx hh ww (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))cls).
 - exact (ArithmeticFusedPathDeclarationOlderEndpoint.older J P H(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)v(rn f D)i(v 5)(v 9)(v 10)(v 11)
 rr ii ff bb (move _ zero_cut)ctx hh ww (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))cls).
Qed.
End ArithmeticFusedPathDeclarationVariable.
Print Assumptions ArithmeticFusedPathDeclarationVariable.variable.
