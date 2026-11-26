(** A retained lambda extends the compact declaration map using syntax
    alone. The current target context and weakened replacement stay scoped
    in its small offset checker, independently of transformed typings. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicDeclarationExtension ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicTargetWindow ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetInsertion ArithmeticCapturedBinderRows ArithmeticFixedOriginOperations ArithmeticProjectedBinderBudget ArithmeticScopeSerialization ArithmeticContextSerialization
 ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCallSyntax ArithmeticFusedZeroBinderPrice ArithmeticContextConstructors
 ArithmeticFusedPathDeclarationRawPrice ArithmeticFusedPathDeclarationNeutralSquare ArithmeticProjectedRawInput ArithmeticContextInsertionBounds
 ArithmeticFactTransport ArithmeticSuccessorDeductions ArithmeticTypingContext ArithmeticNormalizedFacts ArithmeticProjectedBinderOffsets.
Module ArithmeticFusedPathDeclarationCompactStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation line:=ArithmeticFusedSymbolicOffsetSite.fields.
Local Abbreviation mapped:=ArithmeticFusedSymbolicDeclarationMap.mapped. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation raw F op xs:=(fact(O.scope_table F)(Succ(O.scope_bound F))op xs).
Local Abbreviation ask n D:=(invoke Context[n;D]).
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Opaque iterate.
Definition point Q F n k C D u:=And(Le k n)(And(raw F Context[n;D])(And(raw F Scope[n;u])(mapped Q F n k u C D))).
Lemma point_ren Q F n k C D u f:rename_formula f(point Q F n k C D u)=point(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,ArithmeticFusedSymbolicDeclarationMap.mapped_ren;reflexivity. Qed.
Lemma point_sub Q F n k C D u f:subst_formula f(point Q F n k C D u)=point(subst_parameters f Q)(O.subst_parameters f F)(subst_term f n)(subst_term f k)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,ArithmeticFusedSymbolicDeclarationMap.mapped_sub;reflexivity. Qed.
Lemma bounded Q F n k C D u:bounded(point Q F n k C D u).
Proof. unfold point;repeat first[apply bounded_and|apply fact_bounded|apply ArithmeticFusedSymbolicDeclarationMap.bounded_map|constructor]. Qed.
Definition initial G Q F T A v (r:nat->term)C (ready:derives G(cfg Q F T A v r)):derives G(point Q F(r 0)Zero C(r 1)(r 2)).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose(ms:=and_left _ _ _ alloc).
 pose(src:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ src)).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (ArithmeticTypingOffsetSetup.source_auxiliary _ _ ms)typed).
 apply and_intro;[apply zero|apply and_intro;[exact(ArithmeticTypingOffsetCarrier.wf_scope _ _ _ _ ms wf)|apply and_intro;[|apply ArithmeticFusedSymbolicDeclarationMap.initial]]].
 exact(ArithmeticTypingOffsetCarrier.typed_subject _ _ _ _ _ _ ms typed).
Qed.
Lemma ask_sub n D f:subst_term f(ask n D)=ask(subst_term f n)(subst_term f D).
Proof. rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma ask_height:height(ask(Var 0)(Var 1))<=256. Proof. vm_compute;lia. Qed.
Definition head G v n D (nn:derives G(Le n(iterate 128 v)))(dd:derives G(Le D(iterate 128 v))):derives G(Le(ask n D)(iterate 390 v)).
Proof.
 eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two _ _ ask_sub eq_refl G n D(iterate 128 v)nn dd)|rewrite <-iterate_add;apply height_monotone;pose proof ask_height;lia].
Qed.
Definition grow G Q F T A v r n k C D u a b x h y typ (ready:derives G(cfg Q F T A v r))(prior:derives G(point Q F n k C D u))
 (step:derives G(line Q n k C D u a b x h y))(decl:derives G(ty Q(Succ n)C a typ)):
 derives G(point Q F(Succ n)(Succ k)(ext C a)(ext D b)y).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose(m:=and_left _ _ _ alloc).
 pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready).
 pose(ss:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))).
 pose(nn:=and_left _ _ _ step). pose(cv:=and_left _ _ _ (and_right _ _ _ step)).
 pose(nb:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(ub:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Shift[Zero;u;y]1 ss)).
 pose(sb:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(bs:=and_left _ _ _ (and_right _ _ _ alloc)). pose(scope_table:=ArithmeticTypingOffsetModels.scope_original _ _ m).
 pose(out:=ArithmeticTypingOffsetModels.target_original _ _ m). pose(scsize:=transitive _ _ _ _ bs(ArithmeticTypingOffsetModels.source_scope_bound _ _ m)).
 pose(op:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))).
 pose(op1:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ i op).
 pose(de:=ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ m(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i decl)).
 pose(bsc:=ArithmeticTypingOffsetCarrier.readback_scope G true F n x h b m(and_right _ _ _ op1)).
 pose(ctx:=and_left _ _ _ (and_right _ _ _ prior)). pose(us:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ prior))).
 pose(serialize:=ArithmeticTypingOffsetInsertion.serialization_capacity _ _ m).
 pose(cd:=ArithmeticContextSerialization.context_code _ _ _ _ _ _ _ scope_table out serialize ctx).
 pose(cb:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ scope_table out serialize bsc).
 assert(nnv:derives G(Le(Succ n)v))by(exact(transitive _ _ _ _ nn nb)).
 pose(uu:=transitive _ _ _ _ ub sb).
 assert(exv:derives G(Le(ext D b)(iterate 128 v)))by(eapply transitive;[eapply ArithmeticFusedSymbolicTargetWindow.bound;[field step|exact cv]|apply monotone;exact nb]).
 pose(ec:=ArithmeticContextConstructors.extension G(O.scope_bound F)(O.scope_table F)n D b scope_table ctx bsc
 (transitive _ _ _ _ (head G v(Succ n)(ext D b)(transitive _ _ _ _ nnv(increasing 128 G v))exv)scsize)).
 assert(us0:ArithmeticProjectedRawInput.scoped G n u)by(exists(O.scope_bound F),(O.scope_table F);split;assumption).
 pose(sh:=ArithmeticFusedPathDeclarationNeutralSquare.line _ _ _ _ (and_left _ _ _ ready)ss).
 assert(margin:derives G(Le(ArithmeticPolynomialShiftSyntax.ArithmeticPolynomialShiftSyntax.capacity n u)(O.scope_bound F))).
 {eapply transitive;[exact(ArithmeticFusedPathDeclarationRawPrice.shift_space G v n u(ArithmeticCallBounds.forget_successor _ _ _ nnv)uu)|].
 eapply transitive;[|exact scsize];apply height_monotone;lia. }
 pose(sy:=ArithmeticFusedPathDeclarationRawPrice.shift _ _ _ _ _ _ scope_table us0 sh margin).
 apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;field prior|apply and_intro;[exact ec|apply and_intro;[field sy|]]].
 pose(p:=fun l:nat=>match l with 0=>n|1=>k|2=>u|3=>a|4=>x|5=>h|_=>b end).
 eapply(ArithmeticFusedSymbolicDeclarationExtension.extension G Q F p C D y).
 apply and_intro;[exact m|apply and_intro;[exact i|apply and_intro]].
 - apply and_intro;[field prior|apply and_intro;[exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ m us)|apply and_intro;[exact de|exact op1]]].
 - apply and_intro;[eapply transitive;[exact nnv|eapply transitive;[apply increasing|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))]]|apply and_intro].
   + eapply transitive;[exact exv|eapply transitive;[|exact(ArithmeticTypingOffsetModels.source_context_bound _ _ m)]]. exact(transitive _ _ _ _ (height_monotone 128 390 ltac:(lia) G v)bs).
   + apply and_intro;[exact cd|apply and_intro;[exact cb|apply and_intro;[exact(ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ m i ss)|field prior]]].
Qed.
End ArithmeticFusedPathDeclarationCompactStep.
Print Assumptions ArithmeticFusedPathDeclarationCompactStep.initial.
Print Assumptions ArithmeticFusedPathDeclarationCompactStep.grow.
