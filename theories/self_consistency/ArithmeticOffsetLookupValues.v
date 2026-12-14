(** The fresh and inherited lookup cases of a direct-offset context map. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticBinaryConstructors ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftSquare ArithmeticIndexOffset ArithmeticIndexOffsetBinder ArithmeticLookupConstructors ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupOperations.
Module ArithmeticOffsetLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetLookupSyntax.ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupOperations.ArithmeticOffsetLookupOperations.
Definition zero_value G P B R W T n k d E A A1 i a j b
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (SA:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;A]))
 (Sa:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;a]))
 (HS:derives G (fact R (Succ B) Shift [Zero;A;a])) (EI:derives G (Eq i Zero))
 (HA:derives G (offset P k d A A1)) (HI:derives G (ArithmeticIndexOffset.offset (Succ k) d i j))
 (Hb:derives G (offset P (Succ k) d a b)) (CE:derives G (fact T (Succ W) Code [E]))
 (HC:derives G (Le (head_limit P B E A1) W)) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A1;j;b]).
Proof.
 pose proof (ArithmeticIndexOffsetBinder.zero G k d j
  (ArithmeticIndexOffset.input_equal G (Succ k) d i Zero j EI HI)) as EJ.
 eapply ArithmeticFactTransport.transport;
 [|eapply ArithmeticLookupConstructors.zero;
  [exact (target_model G P B R W T HM)|exact CE|
   exact (shift G P B R W T n k d A a A1 b HM HK HD SA Sa HS HA Hb)|
   eapply head_bound;[exact HC|apply zero|exact (field G P (Succ k) d a b 3 Hb)]]].
 split;[apply eq_reflexivity|split;[apply symmetry;exact EJ|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition inherited_value G P B R W T n D E k d A1 a j b l t m u
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (Sa:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;a]))
 (HS:derives G (fact R (Succ B) Shift [Zero;t;a]))
 (HL:derives G (fact R (Succ B) Lookup [D;l;t])) (EJ:derives G (Eq j (Succ m)))
 (HT:derives G (offset P k d t u)) (HI:derives G (ArithmeticIndexOffset.offset k d l m))
 (Hb:derives G (offset P (Succ k) d a b))
 (HP:derives G (mapped P B R W T D E k d)) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W)) (BJ:derives G (Le j (Add B (source_bound P)))) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A1;j;b]).
Proof.
 assert (BM:derives G (Le (Succ m) (Add B (source_bound P)))).
 { eapply left_equality;[exact EJ|exact BJ]. }
 eapply ArithmeticFactTransport.transport;
 [|eapply ArithmeticLookupConstructors.successor;
  [exact (target_model G P B R W T HM)|exact CA|
   exact (use_map G P B R W T D E k d l t m u HP HD HL HI HT)|
   exact (shift G P B R W T n k d t a u b HM HK HD ST Sa HS HT Hb)|
   eapply head_bound;[exact HC|exact BM|exact (field G P (Succ k) d a b 3 Hb)]]].
 split;[apply eq_reflexivity|split;[apply symmetry;exact EJ|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition from_index G P B R W T n D E k d A1 a j b l t m
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (Sa:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;a]))
 (HS:derives G (fact R (Succ B) Shift [Zero;t;a]))
 (HL:derives G (fact R (Succ B) Lookup [D;l;t]))
 (EJ:derives G (Eq j (Succ m))) (HI:derives G (ArithmeticIndexOffset.offset k d l m))
 (Hb:derives G (offset P (Succ k) d a b))
 (HP:derives G (mapped P B R W T D E k d)) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W)) (BJ:derives G (Le j (Add B (source_bound P)))) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A1;j;b]).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite ready_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ S Sa) as PSa;rewrite fact_rename in PSa;cbn [map rename_term] in PSa.
 pose proof (renaming _ _ S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (renaming _ _ S HL) as PHL;rewrite fact_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (renaming _ _ S Hb) as PHb;rewrite offset_rename in PHb;cbn [map rename_term] in PHb.
 pose proof (renaming _ _ S HP) as PHP;rewrite mapped_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (renaming _ _ S CA) as PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ S BJ) as PBJ;cbn [map rename_term] in PBJ.
 pose proof (renaming _ _ S EJ) as PEJ;cbn [map rename_term] in PEJ.
 pose proof (renaming _ _ S HI) as PHI;rewrite ArithmeticIndexOffset.offset_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (renaming _ _ S HC) as PHC;cbn [rename_formula] in PHC;rewrite head_limit_rename in PHC.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n k d t
  (setup G P B R W T HM) HD HK ST)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
 eapply (inherited_value _ (rename_parameters S P));
 [relax PHM|relax PHK|relax PHD|relax PST|relax PSa|relax PHS|relax PHL|relax PEJ|
  eapply and_right;apply here|relax PHI|relax PHb|relax PHP|relax PCA|relax PHC|relax PBJ].
Defined.
Definition successor_value G P B R W T n D E k d A1 i a j b l t
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (Sa:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;a]))
 (HS:derives G (fact R (Succ B) Shift [Zero;t;a]))
 (HL:derives G (fact R (Succ B) Lookup [D;l;t]))
 (EI:derives G (Eq i (Succ l))) (HI:derives G (ArithmeticIndexOffset.offset (Succ k) d i j))
 (Hb:derives G (offset P (Succ k) d a b))
 (HP:derives G (mapped P B R W T D E k d)) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W)) (BJ:derives G (Le j (Add B (source_bound P)))) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A1;j;b]).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite ready_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ S Sa) as PSa;rewrite fact_rename in PSa;cbn [map rename_term] in PSa.
 pose proof (renaming _ _ S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (renaming _ _ S HL) as PHL;rewrite fact_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (renaming _ _ S Hb) as PHb;rewrite offset_rename in PHb;cbn [map rename_term] in PHb.
 pose proof (renaming _ _ S HP) as PHP;rewrite mapped_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (renaming _ _ S CA) as PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ S BJ) as PBJ;cbn [map rename_term] in PBJ.
 pose proof (renaming _ _ S HC) as PHC;cbn [rename_formula] in PHC;rewrite head_limit_rename in PHC.
 eapply ex_elim;[exact (ArithmeticIndexOffsetBinder.predecessor G k d l j
  (ArithmeticIndexOffset.input_equal G (Succ k) d i (Succ l) j EI HI))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
 eapply (from_index _ (rename_parameters S P));
 [relax PHM|relax PHK|relax PHD|relax PST|relax PSa|relax PHS|relax PHL|
  eapply and_right;eapply and_right;apply here|eapply and_left;eapply and_right;apply here|
  relax PHb|relax PHP|relax PCA|relax PHC|relax PBJ].
Defined.
End ArithmeticOffsetLookupValues.
Print Assumptions ArithmeticOffsetLookupValues.zero_value.
Print Assumptions ArithmeticOffsetLookupValues.successor_value.
