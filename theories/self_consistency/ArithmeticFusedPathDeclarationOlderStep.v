(** The older declarations are replayed from the root context. Their two
    adjacent offsets make the parent source classifier exactly the next
    target classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetCarrier ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftExtension ArithmeticOffsetShiftCoherence ArithmeticFixedOriginOperations ArithmeticModelCarrier ArithmeticOffsetLookupOperations
 ArithmeticFusedSymbolicDeclarationExtension ArithmeticFusedSymbolicDeclarationStep ArithmeticFusedSymbolicFreshLookup
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedPathDeclarationOlderMap
 ArithmeticFusedPathDeclarationSelected ArithmeticLookupConstructors ArithmeticTypedSourceTransfer ArithmeticSortedLookupExtension
 ArithmeticParallelPassObservation ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening.
Module ArithmeticFusedPathDeclarationOlderStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module M:=ArithmeticFusedPathDeclarationOlderMap.ArithmeticFusedPathDeclarationOlderMap.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation sub:=O.substitutions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Abbreviation code F t:=(fact(O.out_original F)(Succ(O.out_bound F))Code[t]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Definition initial G Q F T A budget r (ready:derives G(cfg Q F T A budget r)):
 derives G(M.tracked Q F(r 0)Zero(ext(r 1)(r 3))(r 1)).
Proof.
 apply M.introduce;intros J f i X go _ lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose(P:=rename_parameters f Q). pose(H:=O.rename_parameters f F). pose(o:=ren f r).
 pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rr).
 eapply (ArithmeticFusedSymbolicDeclarationExtension.previous J P(o 1)(o 3)i X);[exact (and_left _ _ _ (and_left _ _ _ inc))|exact lk|].
 intros K g a move pre sh;rewrite M.package_ren;cbn [rename_term].
 pose proof(move _ rr) as r1;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in r1.
 pose(V:=O.rename_parameters g H). pose(v:=ren g o). pose(W:=rename_parameters g P).
 pose(ii:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ r1).
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r1)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r1))))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ orig)).
 pose(old:=ArithmeticTypedSourceTransfer.numeric K W _ Lookup [v 1;rn g i;a]ii pre).
 pose(scope:=ArithmeticOffsetLookupOperations.lookup_scope K(sub V)(O.scope_bound V)(O.scope_table V)(O.out_bound V)(O.out_original V)
 (v 0)(v 1)(rn g i)a (ArithmeticTypingOffsetModels.lookup_ready _ _ m)
 (ArithmeticTypingOffsetCarrier.typed_context K V (v 0)(v 1)(v 2)(v 3)m typed)(ArithmeticTypingOffsetModels.old_scope_fact _ _ _ _ m old)).
 pose(first:=ArithmeticFixedOriginOperations.zero_offset K V(v 0)a m scope).
 pose(fit:=ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ Zero r1 (zero _ _)).
 eapply (M.pack K V(v 0)Zero(v 1)(rn g i)(rn g X)a a);apply and_intro;[exact scope|apply and_intro;[exact first|apply and_intro]].
 - eapply (ArithmeticOffsetShiftExtension.advance K(sub V)(v 0)Zero Zero a a(rn g X));[exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ m)|
 exact (ArithmeticCallBounds.forget_successor _ _ _ fit)|apply zero|exact scope|exact first|exact (ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ m ii sh)].
 - exact (ArithmeticTypingOffsetModels.old_fact _ _ _ _ m old).
Qed.

Definition advance G F n j D b i X Y a V
 (mm:derives G(ArithmeticTypingOffsetSetup.conditions F))(fit:derives G(Le(Succ(Succ j))(U.source_bound(sub F))))
 (space:derives G(Le(ext D b)(O.context_bound F)))(idx:derives G(Le(Succ i)(O.scope_bound F)))(cb:derives G(code F b))
 (sh:derives G(ArithmeticTypingOffsetOrigin.shifted F Zero X Y))(old:derives G(M.pair F n j D i X a V)):
 derives G(M.package F n (Succ j)(ext D b)(Succ i)Y).
Proof.
 pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ mm).
 pose(scope:=and_left _ _ _ old). pose(first:=and_left _ _ _ (and_right _ _ _ old)).
 pose(last:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(lk:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(op:=ArithmeticOffsetShiftCoherence.adjacent G (U.coherence(sub F))Zero j a V X (U.coherence_conditions _ _ ms)first last).
 pose(op1:=ArithmeticModelCarrier.original_fact G _ _ _ _ Shift [Zero;V;X](ArithmeticTypingOffsetInsertion.raw_target _ _ mm)
 (U.raw_source_model _ _ ms)(ArithmeticTypingOffsetModels.target_original _ _ mm)op).
 pose(head:=ArithmeticFusedSymbolicDeclarationStep.head G F D b (Succ i)X mm space idx (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero(Succ j)a X 3 last)).
 apply (M.pack _ _ _ _ _ _ _ a X);apply and_intro;[exact scope|apply and_intro;[exact last|apply and_intro]].
 - exact (ArithmeticOffsetShiftExtension.advance G(sub F)n Zero(Succ j)a X Y ms fit(zero _ _)scope last sh).
 - exact (ArithmeticLookupConstructors.successor G (O.out_bound F)(O.out_original F)D b i V X (ArithmeticTypingOffsetModels.target_original _ _ mm)cb lk op1 head).
Qed.

Definition later G Q F T A budget r j C D b a i Y (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q)))
 (space:derives G(Le(ext D b)(O.context_bound F)))(cb:derives G(code F b))(tracked:derives G(M.tracked Q F(r 0)j C D))
 (above:derives G(Le j i))(lk:derives G(get Q(ext C a)(Succ(Succ i))Y)):derives G(M.package F(r 0)(Succ j)(ext D b)(Succ i)Y).
Proof.
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready).
 eapply (ArithmeticFusedSymbolicDeclarationExtension.previous G Q C a(Succ i)Y);[exact (and_left _ _ _ (and_left _ _ _ inc))|exact lk|].
 intros J f X go pre sh;rewrite M.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(go _ ready) as r1;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in r1.
 pose proof(go _ tracked) as tr;rewrite M.tracked_ren in tr.
 pose(H:=O.rename_parameters f F). pose(P:=rename_parameters f Q). pose(v:=ren f r).
 pose(old:=M.at_lookup J P H(v 0)(rn f j)(rn f C)(rn f D)(rn f i)X tr(go _ above)pre).
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r1)))).
 pose(ii:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ r1).
 pose(ib:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[rn f C;Succ(rn f i);X]1 pre)).
 pose(idx:=transitive _ _ _ _ ib (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ii)))(ArithmeticTypingOffsetModels.source_scope_bound _ _ m))).
 pose(raw:=ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ m ii sh).
 pose(fit:=ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ r1 (go _ small)).
 eapply M.open0;[exact old|];intros K g t V move pair;rewrite M.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof(go _ space) as sp;cbn [rename_formula] in sp;rewrite ArithmeticBinaryConstructors.binary_rename in sp.
 pose proof(move _ sp) as sp1;cbn [rename_formula] in sp1;rewrite ArithmeticBinaryConstructors.binary_rename in sp1.
 pose proof(go _ cb) as cd;rewrite fact_rename in cd;pose proof(move _ cd)as cd1;rewrite fact_rename in cd1.
 pose proof(move _ raw)as sr;rewrite ArithmeticTypingOffsetOrigin.shifted_rename in sr.
 eapply advance;[exact mm|exact (move _ fit)|exact sp1|exact (move _ idx)|exact cd1|exact sr|exact pair].
Qed.

Definition reindex G F n j D Y i k (e:derives G(Eq i k))(x:derives G(M.package F n j D i Y)):derives G(M.package F n j D k Y).
Proof. pose proof(eq_subst G i k (M.package(O.rename_parameters S F)(shift_term n)(shift_term j)(shift_term D)(Var 0)(shift_term Y)))as z.
 unfold inst in z;rewrite !M.package_sub,!O.parameters_inst,!ArithmeticEquality.instantiate_shift_term in z;exact (z e x). Qed.

Definition branch G Q F T A budget r j C D b a i Y (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q)))
 (space:derives G(Le(ext D b)(O.context_bound F)))(cb:derives G(code F b))(tracked:derives G(M.tracked Q F(r 0)j C D))
 (above:derives G(Le(Succ j)i))(lk:derives G(get Q(ext C a)(Succ i)Y)):derives G(M.package F(r 0)(Succ j)(ext D b)i Y).
Proof.
 eapply (ArithmeticSortedLookupExtension.split_index G i);[intros J f go e|intros J f k go e].
 - apply false_elim;eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible J(rn f j))|].
   eapply transitive;[exact (go _ above)|eapply left_equality;[apply symmetry;exact e|apply zero]].
 - rewrite M.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
   eapply reindex;[apply symmetry;exact e|].
   pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
   pose proof(go _ space)as ss;cbn [rename_formula] in ss;rewrite ArithmeticBinaryConstructors.binary_rename in ss.
   pose proof(go _ cb)as cc;rewrite fact_rename in cc.
   pose proof(go _ tracked)as tt;rewrite M.tracked_ren in tt.
   pose proof(go _ lk)as l;rewrite fact_rename in l;cbn [map] in l;rewrite ArithmeticBinaryConstructors.binary_rename in l.
   eapply (later J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(rn f j)(rn f C)(rn f D)(rn f b)(rn f a)k(rn f Y));
   [exact rr|exact (go _ small)|exact ss|exact cc|exact tt|eapply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact e|exact (go _ above)]|
   eapply ArithmeticFactTransport.transport;[|exact l];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|apply successor;exact e]].
Qed.
Definition step G Q F T A budget r j C D b a (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q)))
 (space:derives G(Le(ext D b)(O.context_bound F)))(cb:derives G(code F b))(tracked:derives G(M.tracked Q F(r 0)j C D)):
 derives G(M.tracked Q F(r 0)(Succ j)(ext C a)(ext D b)).
Proof. apply M.introduce;intros J f i Y go above lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk|-*.
 pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(go _ space)as ss;cbn [rename_formula] in ss;rewrite ArithmeticBinaryConstructors.binary_rename in ss.
 pose proof(go _ cb)as cc;rewrite fact_rename in cc.
 pose proof(go _ tracked)as tr;rewrite M.tracked_ren in tr.
 exact (branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rr (go _ small) ss cc tr above lk).
Qed.
End ArithmeticFusedPathDeclarationOlderStep.
Print Assumptions ArithmeticFusedPathDeclarationOlderStep.initial.
Print Assumptions ArithmeticFusedPathDeclarationOlderStep.step.
