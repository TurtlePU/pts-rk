(** Both outcomes of stripping one original head beta. A retained lambda
    computes its residual contractum and keeps the two original script shapes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds
 ArithmeticProjectedRawInput ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations ArithmeticFusedSymbolicHeadBetaSquare ArithmeticFusedSymbolicHeadResidual
 ArithmeticFusedSymbolicHeadData ArithmeticGuardedSubstitutionSweep ArithmeticSuperdevelopmentSubstitutionScope ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticWeakReadbackConstructors ArithmeticScopeViews ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentTriangleNode ArithmeticFactTransport.
Module ArithmeticFusedSymbolicHeadRootBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action. Local Abbreviation after:=ArithmeticFusedSymbolicHeadResidual.result. Local Abbreviation stored:=ArithmeticFusedSymbolicHeadData.stored.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation cert:=(binary SContract).
Definition shape (p:nat->term) t:=(ArithmeticNormalizedFacts.fact (p 5)(Succ (p 2)) ArithmeticNormalizedProgram.NShape [t]).
Local Abbreviation pRen:=ArithmeticFusedSymbolicHeadStore.ren. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition depth G n u b (h:derives G (Le(Add n u)b)):derives G (Le n b).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact h]. Defined.
Definition destination G b p n u (M:derives G (ready b p))(h:derives G (Le(Add n u)b)):derives G (Le u (p 0)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact h|]].
 eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 299)|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))]. Defined.
Definition source G p n t u (e:derives G (step p n t u)):derives G (Le t (p 0)).
Proof. pose (q:=fun i:nat=>match i with 0=>p 0|_=>p 4 end);exact (ArithmeticSuperdevelopmentSubstitutionScope.field G q n t u 1 e). Defined.
Definition scope_parts G b p n A B a (M:derives G (ready b p))(s:derives G (stored p n (app(lam A B)a))):
 (derives G (stored p n A)*derives G (stored p (Succ n)B)*derives G (stored p n a))%type.
Proof.
 pose (mr:=and_left _ _ _ M);pose (parts:=ArithmeticScopeViews.node_children G AppNode _ _ _ _ _ mr s).
 pose (fn:=ArithmeticScopeViews.node_children G LamNode _ _ _ _ _ mr (and_left _ _ _ parts)).
 exact (and_left _ _ _ fn,and_right _ _ _ fn,and_right _ _ _ parts).
Defined.
Definition root G b p n A B a c u v (M:derives G (ready b p))(w:derives G (action p n (app(lam A B)a)c u))
 (h:derives G (Le(Add n u)b))(e:derives G (step p n (app(lam A B)a)v)):
 (derives G (stored p n (app(lam A B)a))*sc G n u*sc G (Succ n)B*sc G n a)%type.
Proof.
 pose (dn:=depth _ _ _ _ h);pose (s:=ArithmeticFusedSymbolicHeadData.endpoint_scope G false _ _ _ _ _ _ M w dn (source _ _ _ _ _ e)).
 pose (t:=ArithmeticFusedSymbolicHeadData.endpoint_scope G true _ _ _ _ _ _ M w dn (destination _ _ _ _ _ M h)).
 destruct (scope_parts _ _ _ _ _ _ _ M s) as [[_ sb] sa].
 exact (s,ArithmeticFusedSymbolicHeadData.expose _ _ _ _ _ M t,ArithmeticFusedSymbolicHeadData.expose _ _ _ _ _ M sb,ArithmeticFusedSymbolicHeadData.expose _ _ _ _ _ M sa).
Defined.
Theorem fired G b p n A B C D a x c u v (M:derives G (ready b p))(width:derives G (Le(Add n u)b))
 (old:derives G (action p n (app(lam A B)a)c u))(whole:derives G (step p n (app(lam A B)a)v))
 (op:derives G (step p n (lam A B)(lam C D)))(arg:derives G (step p n a x))
 (orig:derives G (raw (p 1)(p 3)B a u))(sub:derives G (raw (p 1)(p 3)D x v)):
 derives G (after p n c u v).
Proof.
 destruct (root _ _ _ _ _ _ _ _ _ _ M old width whole) as [[[_ su] sb] sa].
 exact (ArithmeticFusedSymbolicHeadResidual.skip _ _ _ _ _ _ (ArithmeticFusedSymbolicHeadBetaSquare.compare _ _ _ _ _ _ _ _ _ _ _ _ M width su sb sa op arg orig sub)).
Qed.
Theorem retained G b p n A B C D a x d e u (M:derives G (ready b p))(width:derives G (Le(Add n u)b))(dc:derives G (Le(cert d e)b))
 (old:derives G (action p n (app(lam A B)a)(cert d e)u))(whole:derives G (step p n (app(lam A B)a)(app(lam C D)x)))
 (op:derives G (step p n (lam A B)(lam C D)))(arg:derives G (step p n a x))
 (orig:derives G (raw (p 1)(p 3)B a u))(sd:derives G (shape p d))(se:derives G (shape p e)):
 derives G (after p n (cert d e)u (app(lam C D)x)).
Proof.
 destruct (root _ _ _ _ _ _ _ _ _ _ M old width whole) as [[[ss su] sb] sa].
 pose (dn:=depth _ _ _ _ width);pose (target:=ArithmeticFusedSymbolicHeadData.image _ _ _ _ _ _ M ss dn whole).
 destruct (scope_parts _ _ _ _ _ _ _ M target) as [[sC sD] sx].
 pose (ex:=ArithmeticFusedSymbolicHeadData.expose _ _ _ _ _ M sx);pose (eD:=ArithmeticFusedSymbolicHeadData.expose _ _ _ _ _ M sD).
 pose (bx:=ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ arg);pose (bfn:=ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ op).
 pose (bD:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (second_bound G TLam C D)) bfn).
 eapply (ArithmeticFusedSymbolicHeadData.replacement G b p n x D _ M ex eD dn bx bD);intros J f y m sub sy.
 pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm.
 pose proof (m _ op) as op';rewrite ArithmeticFusedSymbolicHeadOperations.step_ren,!binary_rename in op'.
 pose proof (m _ arg) as arg';rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in arg'.
 pose proof (m _ orig) as r0;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in r0.
 pose (join:=ArithmeticFusedSymbolicHeadBetaSquare.compare J (rn f b)(pRen f p) (rn f n)(rn f A)(rn f B)(rn f C)(rn f D)(rn f a)(rn f x)(rn f u)y
 mm (m _ width)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa) op' arg' r0 sub).
 rewrite ArithmeticFusedSymbolicHeadResidual.result_ren,!binary_rename;unshelve eapply (ArithmeticFusedSymbolicHeadResidual.take _ _ _ _ _ _ _ _ join).
 eapply ArithmeticWeakReadbackConstructors.beta;[field mm| | | | | |exact sub| |].
 - pose proof (m _ sd) as h;unfold shape in h;rewrite ArithmeticNormalizedFacts.fact_rename in h;exact h.
 - pose proof (m _ se) as h;unfold shape in h;rewrite ArithmeticNormalizedFacts.fact_rename in h;exact h.
 - pose proof (m _ sC) as h;unfold stored in h;rewrite fact_rename in h;exact h.
 - pose proof (m _ sD) as h;unfold stored in h;rewrite fact_rename in h;exact h.
 - pose proof (m _ sx) as h;unfold stored in h;rewrite fact_rename in h;exact h.
 - eapply ArithmeticFusedSymbolicHeadData.scope;[exact mm|exact sy|apply successor_right,ArithmeticFusedSymbolicHeadData.depth;exact (m _ dn)|exact (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ join)].
 - pose proof (m _ (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ whole)) as bound;cbn [rename_formula] in bound;rewrite !binary_rename in bound.
   pose proof (m _ dc) as script;cbn [rename_formula] in script;rewrite binary_rename in script.
   exact (ArithmeticFusedSymbolicHeadData.weak_price _ _ _ _ _ _ _ mm (m _ dn) bound script (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ join)).
Qed.
End ArithmeticFusedSymbolicHeadRootBeta.
Print Assumptions ArithmeticFusedSymbolicHeadRootBeta.fired.
Print Assumptions ArithmeticFusedSymbolicHeadRootBeta.retained.
