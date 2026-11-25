(** Actual initial-prefix lookup maps. The source, offset and destination
    models stay fixed when the target context gains a declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticLookupConstructors
 ArithmeticIndexOffset ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero
 ArithmeticOffsetShiftTotality ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupOperations.
Module ArithmeticOffsetPrefixLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetLookupSyntax.ArithmeticOffsetLookupSyntax
 ArithmeticOffsetLookupOperations.ArithmeticOffsetLookupOperations.

Definition identity_value G P B R W T D i a j b
 (HM:derives G (ready P B R W T)) (HC:derives G (Le B W))
 (HL:derives G (fact R (Succ B) Lookup [D;i;a]))
 (HI:derives G (ArithmeticIndexOffset.offset Zero Zero i j))
 (HO:derives G (offset P Zero Zero a b)) : derives G (fact T (Succ W) Lookup [D;j;b]).
Proof.
 assert (EI:derives G (Eq j i)).
 { eapply ArithmeticEquality.transitivity;
   [exact (ArithmeticIndexOffset.above_value G Zero Zero i j (zero G i) HI)|apply arithmetic,addition_zero]. }
 pose proof (ArithmeticOffsetShiftZero.zero_identity G (coherence P) Zero a b
  (coherence_conditions G P (setup G P B R W T HM)) HO) as EA.
 eapply transport;[|exact (ArithmeticModelCarrier.original_fact G B W R T Lookup [D;i;a]
  HC (source_model G P B R W T HM) (target_model G P B R W T HM) HL)].
 split;[apply eq_reflexivity|split;[apply symmetry;exact EI|split;[apply symmetry;exact EA|exact tt]]].
Defined.

Definition identity G P B R W T D (HM:derives G (ready P B R W T))
 (HC:derives G (Le B W)) : derives G (mapped P B R W T D D Zero Zero).
Proof.
 pose proof (push 4 (bound P B) G _ HM) as PM;unfold raise in PM;rewrite ready_rename in PM.
 pose proof (push 4 (bound P B) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC.
 unfold mapped;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply identity_value;[relax PM|relax PC|apply under,under,here|apply under,here|apply here].
Defined.

Definition successor_value G P B R W T D E d A i a j b z
 (HM:derives G (ready P B R W T)) (CR:derives G (Le (raw_source_bound P) W))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (HP:derives G (mapped P B R W T D E Zero d))
 (CA:derives G (fact T (Succ W) Code [A]))
 (HC:derives G (Le (head_limit P B E A) W))
 (HL:derives G (fact R (Succ B) Lookup [D;i;a]))
 (HI:derives G (ArithmeticIndexOffset.offset Zero (Succ d) i j))
 (HB:derives G (offset P Zero (Succ d) a b)) (HZ:derives G (offset P Zero d a z)) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A;j;b]).
Proof.
 assert (EI:derives G (Eq j (Succ (Add i d)))).
 { eapply ArithmeticEquality.transitivity;
   [exact (ArithmeticIndexOffset.above_value G Zero (Succ d) i j (zero G i) HI)|apply arithmetic,addition_successor]. }
 assert (PI:derives G (ArithmeticIndexOffset.offset Zero d i (Add i d)))
  by (apply or_right,and_intro;[apply zero|apply eq_reflexivity]).
 pose proof (use_map G P B R W T D E Zero d i a (Add i d) z HP
  (forget_successor _ _ _ HD) HL PI HZ) as PL.
 assert (HS:derives G (fact T (Succ W) Shift [Zero;z;b])).
 { exact (ArithmeticModelCarrier.original_fact G (raw_source_bound P) W (raw_source_table P) T
   Shift [Zero;z;b] CR (raw_source_model G P (setup G P B R W T HM))
   (target_model G P B R W T HM)
   (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) Zero d a z b
    (coherence_conditions G P (setup G P B R W T HM)) HZ HB)). }
 eapply transport;[|eapply ArithmeticLookupConstructors.successor;
  [exact (target_model G P B R W T HM)|exact CA|exact PL|exact HS|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]]].
 - eapply head_bound;[exact HC| |exact (field G P Zero (Succ d) a b 3 HB)].
   eapply left_equality;[exact EI|exact (index_bound G P B R D Zero (Succ d) i a j HD HL HI)].
Defined.

Definition point_value G P B R W T n D E d A i a j b
 (HM:derives G (ready P B R W T)) (CR:derives G (Le (raw_source_bound P) W))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (SC:derives G (fact R (Succ B) Context [n;D]))
 (HP:derives G (mapped P B R W T D E Zero d))
 (CA:derives G (fact T (Succ W) Code [A]))
 (HC:derives G (Le (head_limit P B E A) W))
 (HL:derives G (fact R (Succ B) Lookup [D;i;a]))
 (HI:derives G (ArithmeticIndexOffset.offset Zero (Succ d) i j))
 (HB:derives G (offset P Zero (Succ d) a b)) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A;j;b]).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite ready_rename in PM.
 pose proof (renaming _ _ S CR) as PR;cbn [rename_formula] in PR.
 pose proof (renaming _ _ S HD) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ S HP) as PP;rewrite mapped_rename in PP.
 pose proof (renaming _ _ S CA) as PA;rewrite fact_rename in PA.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite head_limit_rename in PC.
 pose proof (renaming _ _ S HL) as PL;rewrite fact_rename in PL.
 pose proof (renaming _ _ S HI) as PI;rewrite ArithmeticIndexOffset.offset_rename in PI.
 pose proof (renaming _ _ S HB) as PB;rewrite offset_rename in PB.
 pose proof (setup G P B R W T HM) as MP.
 pose proof (coherence_conditions G P MP) as MC.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (source_bound P) (source_table P)
  (offset_bound P) (offset_syntax P) (offset_table P) d n Zero a
  (ArithmeticOffsetSubstitutionSetup.source_model G P MP)
  (ArithmeticOffsetShiftCoherenceSetup.original_model G (coherence P) MC)
  (ArithmeticOffsetShiftCoherenceSetup.offset_model G (coherence P) MC)
  (offset_capacity G P MP) (forget_successor _ _ _ HD) (zero G n)
  (lookup_scope G P B R W T n D i a HM SC HL))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
 eapply successor_value;
 [relax PM|relax PR|relax PD|relax PP|relax PA|relax PC|relax PL|relax PI|relax PB|
  eapply and_right;eapply and_right;apply here].
Defined.

Definition extension G P B R W T n D E d A
 (HM:derives G (ready P B R W T)) (CR:derives G (Le (raw_source_bound P) W))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (SC:derives G (fact R (Succ B) Context [n;D]))
 (HP:derives G (mapped P B R W T D E Zero d))
 (CA:derives G (fact T (Succ W) Code [A]))
 (HC:derives G (Le (head_limit P B E A) W)) :
 derives G (mapped P B R W T D (binary GExtend E A) Zero (Succ d)).
Proof.
 pose proof (push 4 (bound P B) G _ HM) as PM;unfold raise in PM;rewrite ready_rename in PM.
 pose proof (push 4 (bound P B) G _ CR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
 pose proof (push 4 (bound P B) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 4 (bound P B) G _ SC) as PS;unfold raise in PS;rewrite fact_rename in PS.
 pose proof (push 4 (bound P B) G _ HP) as PP;unfold raise in PP;rewrite mapped_rename in PP.
 pose proof (push 4 (bound P B) G _ CA) as PA;unfold raise in PA;rewrite fact_rename in PA.
 pose proof (push 4 (bound P B) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite head_limit_rename in PC.
 unfold mapped;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply point_value;
 [relax PM|relax PR|relax PD|relax PS|relax PP|relax PA|relax PC|
  apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticOffsetPrefixLookup.
Print Assumptions ArithmeticOffsetPrefixLookup.identity.
Print Assumptions ArithmeticOffsetPrefixLookup.extension.
