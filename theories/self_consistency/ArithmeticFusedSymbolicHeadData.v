(** Weak endpoint and superdevelopment image scopes in the fixed store,
    and a genuinely computed replacement in that same raw table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations
 ArithmeticScopeCarrier ArithmeticScopeModelRecovery ArithmeticSubstitutionModelRecovery ArithmeticExistingRawSubstitution ArithmeticGuardedSubstitutionSweep
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticWeakTargetModelRecovery ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticSuperdevelopmentSubstitutionScope ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticModelCarrier ArithmeticFormulaActions.
Module ArithmeticFusedSymbolicHeadData.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step. Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation pRen:=ArithmeticFusedSymbolicHeadStore.ren.
Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit. Local Abbreviation target:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Local Abbreviation query:=ArithmeticNormalizedProgram.query. Local Abbreviation endpoint:=ArithmeticReadbackScopeSyntax.endpoint.
Definition stored (p:nat->term)n t:=fact (p 3)(Succ(p 1)) Scope [n;t].
Definition expose G b p n t (M:derives G (ready b p))(s:derives G (stored p n t)):sc G n t.
Proof. exists (p 1),(p 3);split;[exact (and_left _ _ _ M)|exact s]. Defined.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition models G b p (M:derives G (ready b p)):derives G (ArithmeticWeakTargetModelRecovery.models
 (p 1)(p 3)(p 2)(p 5)(p 1)(p 3)(p 2)(p 5)(Add b(p 0))b).
Proof. unfold ArithmeticWeakTargetModelRecovery.models;pose (pay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)));repeat first [field M|field pay|apply and_intro]. Defined.
Definition depth G n b V (w:derives G (Le n b)):derives G (Le n (Add b V)).
Proof. eapply transitive;[exact w|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition code G x b V (w:derives G (Le x V)):derives G (Le x (Add b V)).
Proof. eapply transitive;[exact w|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition scope G b p n t (M:derives G (ready b p))(s:sc G n t)(dn:derives G (Le n (Succ(Add b(p 0)))))(dt:derives G (Le t (p 0))):derives G (stored p n t).
Proof. eapply ArithmeticProjectedRawInput.small;[field M|exact s|exact dn|apply successor_right,code,dt|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))]. Defined.
Definition endpoint_scope G out b p n t c u (M:derives G (ready b p))(w:derives G (action p n t c u))
 (dn:derives G (Le n b))(dt:derives G (Le (endpoint out t u)(p 0))):derives G (stored p n (endpoint out t u)).
Proof.
 pose (m:=models _ _ _ M).
 eapply (ArithmeticReadbackScopes.endpoint_scope G ArithmeticReadbackScopeSyntax.WeakRead out (p 2)(p 1)(p 1)(p 3)(p 5)(p 3) n t c u);
 [apply reflexive|field M|field M|field M|exact w|].
 eapply ArithmeticScopeCarrier.head_bound;[apply ArithmeticScopeModelRecovery.data_cover;exact (ArithmeticWeakTargetModelRecovery.scope_capacity _ _ _ _ _ _ _ _ _ _ _ m)|
 apply successor_right,depth,dn|apply successor_right,code,dt].
Qed.
Definition weak_price G b p n x c y (M:derives G (ready b p))(dn:derives G (Le n b))(dx:derives G (Le x (p 0)))(dc:derives G (Le c b))(dy:derives G (Le y(p 0))):
 derives G (Le (query ArithmeticNormalizedProgram.WeakTarget [n;x;c;y])(p 2)).
Proof. eapply ArithmeticWeakTargetModelRecovery.head_cover;[exact (models _ _ _ M)|apply depth,dn|apply code,dx|exact dc|apply code,dy]. Defined.
Definition image G b p n t u (M:derives G (ready b p))(src:derives G (stored p n t))(dn:derives G (Le n b))(e:derives G (step p n t u)):
 derives G (stored p n u).
Proof.
 pose (W:=Add (p 1)(target(p 0)(p 1)));eapply (ArithmeticProjectedRawInput.fresh G W);intros J f R m mr.
 pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm;pose (pre:=and_left _ _ _ mm).
 pose proof (m _ src) as s;unfold stored in s;rewrite fact_rename in s.
 pose proof (m _ e) as a;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in a.
 pose proof (m _ (ArithmeticDigitBounds.extend_left G (p 1)(target(p 0)(p 1)))) as hi;cbn [rename_formula] in hi;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename in hi.
 pose (incl:=m _ (ArithmeticAdditionCancellation.extend_right G (p 1)(target(p 0)(p 1)))).
 pose (s0:=ArithmeticModelCarrier.original_fact J (rn f(p 1))(rn f W)(rn f(p 3))R Scope [rn f n;rn f t] incl pre mr s).
 pose (s1:=ArithmeticSuperdevelopmentSubstitutionScope.original_scope J (rn f(p 0))(rn f(p 4))(rn f(p 1))(rn f(p 3))(rn f W)R (rn f n)(rn f t)(rn f u)
 (and_left _ _ _ (and_right _ _ _ mm))pre mr hi a s0).
 unfold stored;rewrite fact_rename;change (derives J (stored (pRen f p)(rn f n)(rn f u))).
 apply (scope _ _ _ _ _ mm);[exists (rn f W),R;split;assumption|apply successor_right,depth;exact (m _ dn)|exact (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ a)].
Qed.
Definition replacement G b p n x B Z (M:derives G (ready b p))(sx:sc G n x)(sb:sc G (Succ n)B)
 (dn:derives G (Le n b))(dx:derives G (Le x (p 0)))(db:derives G (Le B (p 0)))
 (go:forall J f y,ext G J f->derives J (raw (rn f(p 1))(rn f(p 3))(rn f B)(rn f x)y)->sc J (rn f n)y->derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (A:=Add b (p 0));pose (nn:=depth _ _ _ (p 0) dn);pose (xx:=code _ _ b _ dx);pose (bb:=code _ _ b _ db).
 eapply (ArithmeticProjectedRawInput.observe G A n Zero x B Z sx sb (zero _ _) nn xx bb);intros J f y m data.
 destruct data as [R mr sub0 sy bound];apply (go J f y m);[|exact sy].
 pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm.
 eapply (ArithmeticSubstitutionModelRecovery.recover _ _ R _ _ (rn f A)(rn f n)Zero (rn f x)(rn f B)y);
 [exact mr|field mm|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mm)))|apply zero| | |exact sub0|exact (m _ nn)|exact (m _ bb)|exact (m _ xx)].
 - eapply ArithmeticProjectedRawInput.small;[exact mr|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|apply ArithmeticSuccessorDeductions.successor_monotone;exact (m _ nn)|apply successor_right;exact (m _ bb)|apply ArithmeticProjectedRawInput.low_cost].
 - eapply ArithmeticProjectedRawInput.small;[exact mr|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)|apply successor_right;exact (m _ nn)|apply successor_right;exact (m _ xx)|apply ArithmeticProjectedRawInput.low_cost].
Qed.
End ArithmeticFusedSymbolicHeadData.
Print Assumptions ArithmeticFusedSymbolicHeadData.endpoint_scope.
Print Assumptions ArithmeticFusedSymbolicHeadData.image.
Print Assumptions ArithmeticFusedSymbolicHeadData.replacement.
