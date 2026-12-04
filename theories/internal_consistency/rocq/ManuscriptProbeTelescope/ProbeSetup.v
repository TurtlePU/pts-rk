(** Fund one intermediate original table and the receiving original/six
    tables from the two source widths. The oldest context is serialized. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticScopeCarrier
 ArithmeticSerializationSyntax ArithmeticSerializationAtoms ArithmeticSerializationStructural ArithmeticSerializationBounds
 ArithmeticFiniteSetActions ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticDomainSyntax.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeDepth Require DepthRoom DepthCalls.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication ProbeBounds.
From ManuscriptProbeTelescope Require Import WeakState.
From ManuscriptProbeTelescope Require ContextSize TypeMap GradeMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ht:=ArithmeticTermTowerBounds.height.
Local Abbreviation limit:=ArithmeticSerializationBounds.limit.
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Local Abbreviation cert:=ArithmeticSerializationSyntax.certificate.
Definition middle V W:=it 1024(Add V W).
Definition receiver V W:=it 256(middle V W).
Definition reserve V W:=it 8(receiver V W).
Definition params V H W R X P T i:=nth i[V;H;R;W;receiver V W;T;receiver V W;P;middle V W;X;middle V W]Zero.
Definition initial p:=context p Zero HeadFacts.empty HeadFacts.empty HeadFacts.probe_types HeadFacts.probe_grades.
Definition ready p c s:=And(resources p)(And(initial p)
 (And(Le ProbeRaw.width(p 6))(Le(ProbeApplication.width c s)(p 4)))).
Lemma heights G V W:derives G(Le(reserve V W)(it 1288(Add V W))).
Proof. apply reflexive. Qed.
Local Lemma unary G (F:term->term) h b t (B:derives G(Le t b))
 (S:subst_term(fun _=>t)(F(Var 0))=F t)(L:ht(F(Var 0))<=h):
 derives G(Le(F t)(it h b)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound (F(Var 0)) G (fun _=>t) b (fun _=>B)) as r.
 rewrite S in r;eapply transitive;[exact r|apply ArithmeticTermTowerBounds.height_monotone,L]. Qed.
Local Lemma telescope_certificate G V W P (M:derives G(model(receiver V W)P(Succ(receiver V W))))
 (H:derives G(Le(limit HeadFacts.probe_types)(receiver V W))):derives G(cert(receiver V W)P HeadFacts.probe_types).
Proof.
 assert(left:derives G(Le(limit HeadFacts.empty)(receiver V W))) by
 (eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,ArithmeticCallBounds.forget_successor,DepthCalls.bin_left|exact H]).
 assert(right:derives G(Le(limit ProbeRaw.U)(receiver V W))) by
 (eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,ArithmeticCallBounds.forget_successor,DepthCalls.bin_right|exact H]).
 apply(ArithmeticSerializationStructural.binary_certificate _ _ _ GExtend _ _ M H);[apply ArithmeticSerializationAtoms.atom_certificate;assumption|].
 apply(ArithmeticSerializationStructural.unary_certificate _ _ _ TSort _ M right).
 apply(ArithmeticSerializationAtoms.atom_certificate _ NZero _ _ M).
 eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact right].
Qed.
Theorem prepare G V H W R X P T c s (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (mid:derives G(model(middle V W)X(Succ(middle V W))))
 (dest:derives G(model(receiver V W)P(Succ(receiver V W))))
 (target:derives G(TypingProgram.model(receiver V W)P(Succ(receiver V W))T))
 (C:derives G(Le c V))(S:derives G(Le s V)):derives G(ready(params V H W R X P T)c s).
Proof.
 assert(vb:derives G(Le V(Add V W))) by apply ArithmeticAdditionCancellation.extend_right.
 assert(wb:derives G(Le W(Add V W))) by apply ArithmeticDigitBounds.extend_left.
 assert(wm:derives G(Le W(middle V W))) by(eapply transitive;[exact wb|apply ArithmeticTermTowerBounds.increasing]).
 assert(mr:derives G(Le(middle V W)(receiver V W))) by apply ArithmeticTermTowerBounds.increasing.
 assert(next:derives G(Le(Succ V)(middle V W))) by(apply(unary _ Succ _ _ _ vb);[reflexivity|vm_compute;lia]).
 assert(sc:derives G(Le(ArithmeticScopeCarrier.scope_limit V)(middle V W))) by
 (apply(unary _ ArithmeticScopeCarrier.scope_limit _ _ _ vb);[apply ArithmeticScopeCarrier.scope_limit_subst|vm_compute;lia]).
 assert(size:derives G(Le(ContextSize.ceiling V)(middle V W))) by
 (apply(unary _ ContextSize.ceiling _ _ _ vb);[reflexivity|vm_compute;lia]).
 assert(mwidth:forall t,derives G(Le t(Add V W))->derives G(Le(DepthRoom.width t)(receiver V W))).
 { intros t fit;eapply transitive;[|exact mr];apply(unary _ DepthRoom.width _ _ _ fit);[reflexivity|vm_compute;lia]. }
 assert(serial:derives G(Le(limit(middle V W))(receiver V W))) by
 (apply(unary _ limit _ _ _ (reflexive G(middle V W)));[apply ArithmeticSerializationBounds.limit_subst|vm_compute;lia]).
 pose proof(ProbeBounds.room _ c s (Add V W)(transitive _ _ _ _ C vb)(transitive _ _ _ _ S vb))as [raw_fee six_fee].
 pose proof(transitive _ _ _ _ raw_fee mr) as raw_room;pose proof(transitive _ _ _ _ six_fee mr) as six_room.
 pose proof(ContextSize.start G V) as sz.
 pose proof(ContextSize.fits G V Zero _ (zero _ _) (and_left _ _ _ sz))as fs.
 assert(pre:derives G(initial(params V H W R X P T))).
 { apply and_intro;[exact sz|apply and_intro;[|apply and_intro;[|apply and_intro]]].
   - exact(and_left _ _ _ (ProbeApplication.prepare _ _ _ _ _ c s dest target raw_room six_room)).
   - apply telescope_certificate;[exact dest|eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;
       exact(transitive _ _ _ _ fs size)|exact serial]].
   - apply TypeMap.start,raw.
   - eapply GradeMap.start;exact six. }
 apply and_intro;[|apply and_intro;[exact pre|apply and_intro;assumption]].
 apply and_intro.
 - apply and_intro;[exact six|apply and_intro;[exact raw|apply and_intro;[exact dest|apply and_intro;[exact target|]]]].
   apply and_intro;[apply mwidth,wb|apply mwidth,vb].
 - apply and_intro;[apply and_intro;[exact mid|apply and_intro;[exact wm|apply and_intro;assumption]]|].
   repeat first[exact next|exact size|exact wm|exact serial|apply reflexive|apply and_intro].
Qed.
Lemma capacity_room G V W t (fit:derives G(Le t(receiver V W))):derives G(Le(cap t)(reserve V W)).
Proof. apply(unary _ (fun x=>cap x) _ _ _ fit);[reflexivity|vm_compute;lia]. Qed.
Print Assumptions prepare.
Print Assumptions capacity_room.
