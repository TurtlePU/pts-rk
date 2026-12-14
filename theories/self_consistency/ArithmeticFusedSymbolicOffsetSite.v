(** The fixed-offset invariant at a reachable source site. A target
    context's formation unlocks its operand and lookup evidence. This
    condition lets path induction recover the parent declaration from
    the child's own well-formedness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticTypingOffsetParameters ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderBudget
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetMove ArithmeticFusedSymbolicOffsetDeclaration
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicVariableDepth ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticTermTowerBounds
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicOffsetSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation dst F:=(target F Zero Zero). Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation src:=ArithmeticProjectedBinderOffsets.origin. Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation rad:=ArithmeticFusedSymbolicTargetWindow.radius.
Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth. Local Abbreviation data:=ArithmeticProjectedBinderBudget.data.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition config Q F T A v (r:nat->term):=And (conditions Q)(And (conditions(target F T A))(And (alloc F v)
 (And (Le (syntax_bound Q)v)(And (Le (normal_bound Q)v)(src F (r 0)(r 1)(r 2)(r 3)(r 7)(r 8)))))).
Lemma config_ren Q F T A v r f:rename_formula f(config Q F T A v r)=config (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f v)(ren f r).
Proof. unfold config;cbn [rename_formula];rewrite !conditions_rename,ArithmeticProjectedBinderBudget.allocation_ren,ArithmeticProjectedBinderOffsets.origin_ren;reflexivity. Qed.
Definition site Q F (r:nat->term)n k C D u:=And (dep (r 0)k n)(And (win (normal_bound Q)C D) (Imp (wf (dst F)n D)(ev Q F r n k C D u))).
Lemma site_ren Q F r n k C D u f:rename_formula f(site Q F r n k C D u)=site (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold site,dep,wf;cbn [rename_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticNormalizedFacts.fact_rename,ArithmeticFusedSymbolicOffsetEvidence.ev_ren;reflexivity. Qed.
Lemma site_sub Q F r n k C D u f:subst_formula f(site Q F r n k C D u)=site (subst_parameters f Q)(O.subst_parameters f F)(fun i=>subst_term f(r i))(subst_term f n)(subst_term f k)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold site,dep,wf,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_sub,fact_subst,ArithmeticFusedSymbolicOffsetEvidence.ev_sub;reflexivity. Qed.
Lemma bounded_site Q F r n k C D u:bounded(site Q F r n k C D u).
Proof. unfold site,dep,wf,win,ArithmeticPairEnvelope.ArithmeticPairEnvelope.envelope;repeat first [apply ArithmeticFusedSymbolicOffsetEvidence.bounded_ev|apply fact_bounded|apply bounded_and|apply bounded_imp|constructor]. Qed.
Definition fields Q n k C E u a b raw h y:=And (Le (Succ n)(normal_bound Q))(And (Le (xt C a)(normal_bound Q))(And (win (normal_bound Q)(xt C a)(xt E b))
 (And (row Q n k u a raw h b)(fact (syntax_table Q)(Succ(syntax_bound Q))Shift [Zero;u;y])))).
Lemma fields_ren Q n k C E u a b raw h y f:rename_formula f(fields Q n k C E u a b raw h y)=
 fields (rename_parameters f Q)(rn f n)(rn f k)(rn f C)(rn f E)(rn f u)(rn f a)(rn f b)(rn f raw)(rn f h)(rn f y).
Proof. unfold fields;cbn [rename_formula rename_term];rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticCapturedBinderRows.row_ren,fact_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition with_operand G Q F T A v r n k C E u a b raw h y c cv (ready:derives G(config Q F T A v r))
 (prior:derives G(site Q F r n k C E u))(line:derives G(fields Q n k C E u a b raw h y))
 (parent:derives G(wf(dst F)n E))(dom:derives G (typed(dst F)n E b(srt c)))(grade:derives G (num(dst F)c cv)):
 derives G(ev Q F r (Succ n)(Succ k)(xt C a)(xt E b)y).
Proof.
 pose (operand:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ prior))parent).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact operand|];intros J f V move pt.
 rewrite ArithmeticFusedSymbolicOffsetEvidence.ev_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (move _ ready) as rr;rewrite config_ren in rr. pose proof (move _ prior) as old;rewrite site_ren in old.
 pose proof (move _ line) as l;rewrite fields_ren in l.
 pose proof (move _ dom) as dd;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename in dd.
 pose proof (move _ grade) as nv;unfold num in nv;rewrite fact_rename in nv.
 pose (P:=rename_parameters f Q). pose (w:=rn f v). pose (N:=rn f n).
 assert (bn:derives J (Le (normal_bound P) w)) by field rr.
 assert (room:derives J (Le (rad(normal_bound P))(width w))).
 { unfold rad,width;eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact bn|apply ArithmeticTermTowerBounds.height_monotone;lia]. }
 assert (bnd:derives J (Le (rn f b)(normal_bound P))).
 { apply ArithmeticDiscreteOrder.reflects;apply (field_bound J (normal_table P) (Succ(normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[N;rn f raw;rn f h;rn f b]3); exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ l))))). }
 pose (d:=and_left _ _ _ old). pose (cap:=and_left _ _ _ l). pose (nw:=transitive _ _ _ _ bn (ArithmeticTermTowerBounds.increasing 307 J w)).
 eapply (ArithmeticFusedSymbolicOffsetMove.point J P (O.rename_parameters f F)w(ren f r)N(rn f k)(rn f C)(rn f E)(rn f u)V(rn f a)(rn f b)(rn f raw)(rn f h)(rn f y)(rn f c)(rn f cv));
 [field rr|field rr|field rr|field rr|exact d| | |exact (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ cap)nw)|exact (transitive _ _ _ _ bnd nw)|exact pt|field l|field l|exact dd|exact nv].
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ d)|eapply transitive;[exact cap|eapply transitive;[exact bn|apply ArithmeticTermTowerBounds.increasing]]].
 - eapply transitive;[eapply ArithmeticFusedSymbolicTargetWindow.bound;[field l|field l]|exact room].
Qed.
Definition advance G Q F T A v r n k C E u a b raw h y (ready:derives G(config Q F T A v r))
 (prior:derives G(site Q F r n k C E u))(line:derives G(fields Q n k C E u a b raw h y)):
 derives G(site Q F r (Succ n)(Succ k)(xt C a)(xt E b)y).
Proof.
 apply and_intro;[eapply (ArithmeticFusedSymbolicVariableDepth.lift G (r 0) k n);[field prior|apply eq_reflexivity|apply eq_reflexivity]|apply and_intro;[field line|apply imp_intro]].
 eapply (ArithmeticFusedSymbolicOffsetDeclaration.open0 _ (target F T A)n E b);[apply under;field ready|apply here|].
 intros J f c cv go parent dom num0;rewrite ArithmeticFusedSymbolicOffsetEvidence.ev_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (with_operand J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f v)(ren f r)(rn f n)(rn f k)(rn f C)(rn f E)(rn f u)(rn f a)(rn f b)(rn f raw)(rn f h)(rn f y)c cv);
 [rewrite <-config_ren;apply go,under;exact ready|rewrite <-site_ren;apply go,under;exact prior|rewrite <-fields_ren;apply go,under;exact line|exact parent|exact dom|exact num0].
Qed.
End ArithmeticFusedSymbolicOffsetSite.
Print Assumptions ArithmeticFusedSymbolicOffsetSite.advance.
