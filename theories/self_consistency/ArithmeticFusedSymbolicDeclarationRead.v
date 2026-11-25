(** A declaration actually looked up in a well-formed source context is
    normal. The comparison model is temporary, so recognizing its
    recorded ReadN output requires no room in the original lookup table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticNormalLookup ArithmeticNormalReadIdentity ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticFusedZeroSelection ArithmeticCapturedBinderRows
 ArithmeticShiftCancellation ArithmeticLookupCases ArithmeticHornCases ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticFactTransport.
Module ArithmeticFusedSymbolicDeclarationRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation get Q D i U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup [D;i;U]). Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation ext:=(binary GExtend). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation total Q:=(Add(normal_bound Q)(syntax_bound Q)).
Definition room Q:=ArithmeticFusedZeroSelection.sum [syntax_bound Q;normal_bound Q;ArithmeticScopeCarrier.scope_limit(total Q);ArithmeticNormalCallBounds.both_head (total Q)(total Q)].
Lemma room_ren Q f:rn f(room Q)=room(rename_parameters f Q).
Proof. unfold room,ArithmeticFusedZeroSelection.sum;cbn [fold_right rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename;reflexivity. Qed.
Local Ltac pay P:=eapply transitive with(t:=room P);[unfold room;ArithmeticFusedZeroSelection.pick|first [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition identity G Q n D i A h V (mq:derives G(conditions Q))(ctx:derives G(wf Q n D))(lk:derives G(get Q D i A))(rd:derives G(read Q n A h V)):
 derives G(Eq A V).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (room Q));intros J f R N T E m _ _ _ _ mm.
 rewrite room_ren in mm. pose (P:=rename_parameters f Q). pose (Z:=ArithmeticTypedModelSyntax.instance(room P)R N T E).
 pose proof (m _ mq) as mr;rewrite conditions_rename in mr. pose proof(m _ ctx) as wf0;unfold wf in wf0;rewrite ArithmeticNormalizedFacts.fact_rename in wf0.
 pose proof (m _ lk) as lookup;rewrite fact_rename in lookup. pose proof(m _ rd) as read0;unfold read in read0;rewrite ArithmeticNormalizedFacts.fact_rename in read0.
 assert (incl:derives J(ArithmeticTypedSourceTransfer.includes P Z)) by (apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mr)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro;pay P]]).
 eapply (ArithmeticNormalReadIdentity.readback_identity J true);[exact (normal_model _ _ mm)| |exact (ArithmeticTypedSourceTransfer.auxiliary J P Z ArithmeticNormalizedProgram.ReadN _ incl read0)].
 eapply (ArithmeticNormalLookup.lookup_normal J (normal_bound P)(syntax_bound P)(syntax_bound Z)(normal_bound Z)(syntax_table P)(syntax_table Z)(normal_table P)(normal_table Z)(rn f n)(rn f D)(rn f i)(rn f A));
 [pay P|pay P|exact (original_model _ _ mr)|exact (original_model _ _ mm)|exact (normal_model _ _ mr)|exact (normal_model _ _ mm)|exact wf0|exact lookup].
Qed.
Definition older G Q n D A u i T raw h V (mq:derives G(conditions Q))(ctx:derives G(wf Q n D))(lk:derives G(get Q (ext D A)(Succ i)T))
 (op:derives G(row Q n Zero u T raw h V)):derives G(get Q D i V).
Proof.
 pose(B:=syntax_bound Q);pose(R:=syntax_table Q);pose(xs:=[ext D A;Succ i;T]).
 eapply ArithmeticHornCases.checker;[|exact (original_model _ _ mq)|exact (and_left _ _ _ lk)|exact (and_right _ _ _ lk)].
 change (ArithmeticHornCases.branches [lookup_zero;lookup_successor] G B R (Succ B)(invoke Lookup xs)(get Q D i V)).
 split;[apply ArithmeticLookupCases.zero_rejects_successor|split;[|exact tt]];unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise;pose(f:=fun j=>5+j).
 match goal with |-derives (?F::?C) _=>pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G B F);pose(mx:=here C F) end.
 pose(detail:=ArithmeticLookupCases.details J true R (Succ B) D A (Succ i)T mx). pose(l:=ArithmeticLookupCases.lookup_premise J R(Succ B)(invoke Lookup xs)mx).
 pose(s:=ArithmeticLookupCases.shift_premise J true R(Succ B)(invoke Lookup xs)mx).
 pose (d:=and_left _ _ _ detail). pose(ix:=imp_elim _ _ _ (arithmetic J _ (successor_injective _ _))(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ detail)))).
 pose(out:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ detail))). pose(P:=rename_parameters f Q).
 assert (pr:derives J(get P(rn f D)(rn f i)(Var 3))) by (eapply ArithmeticFactTransport.transport;[|exact l];eqs).
 assert (sh:derives J(fact(syntax_table P)(Succ(syntax_bound P)) Shift [Zero;Var 3;rn f T])) by (eapply ArithmeticFactTransport.transport;[|exact s];eqs).
 pose proof(m _ mq) as mm;rewrite conditions_rename in mm. pose proof(m _ op) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 pose proof(m _ ctx) as ww;unfold wf in ww;rewrite ArithmeticNormalizedFacts.fact_rename in ww.
 pose(cancel:=ArithmeticShiftCancellation.cancel J (syntax_bound P)(syntax_table P) Zero (rn f u)(Var 3)(rn f T)(rn f raw)(original_model _ _ mm)sh(and_left _ _ _ rr)).
 assert (read0:derives J(read P(rn f n)(Var 3)(rn f h)(rn f V))) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ rr)];eqs).
 pose (end0:=identity J P(rn f n)(rn f D)(rn f i)(Var 3)(rn f h)(rn f V)mm ww pr read0).
 rewrite fact_rename;eapply ArithmeticFactTransport.transport;[|exact pr];eqs.
Qed.
End ArithmeticFusedSymbolicDeclarationRead.
Print Assumptions ArithmeticFusedSymbolicDeclarationRead.older.
