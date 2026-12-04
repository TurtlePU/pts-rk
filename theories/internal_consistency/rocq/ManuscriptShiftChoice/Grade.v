(** Compare the regenerated formation with an independently selected typing in
    the extended telescope.  The universe code is preserved by the original
    weakening; the tagger and the measured proof travel together. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptLookupFull Require Port Rows Extension Invariant Carry.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation le G n m := (derives G (Le n m)).

Lemma trace_move G J f e tags (move : mv G J f) (world : Agreement.trace G e tags) :
 Agreement.trace J (act f e) (rn f tags).
Proof.
 destruct world as [start room model]. constructor.
 - rewrite <-TraceEntry.entry_ren. exact (move _ start).
 - rewrite <-TraceEntry.comparison_room_ren. exact (move _ room).
 - pose proof (move _ model) as M. rewrite TagInductionRules.model_ren in M. exact M.
Qed.

Lemma selection_move G J f e tags d C s x i (move : mv G J f)
 (a : FormationChoice.selected G e tags d C s x i) :
 FormationChoice.selected J (act f e) (rn f tags) (rn f d) (rn f C) (rn f s) (rn f x) (rn f i).
Proof.
 destruct a as [c u m h formed measured paid].
 eapply (FormationChoice.Select _ _ _ _ _ _ _ _ (rn f c) (rn f u) (rn f m) (rn f h)).
 - pose proof (move _ formed) as H. rewrite Choice.formed_ren in H. exact H.
 - pose proof (move _ measured) as H. unfold Depth.tree in H. rewrite DepthView.row_ren in H. exact H.
 - exact (move _ paid).
Qed.

Theorem promote G e tags W R V H d C s a g cap c h K x m
 (world : Agreement.trace G e tags) (src : derives G (model W R (Succ W)))
 (dim : derives G (Depth.model V H)) (raw_room : le G W (e 0)) (height_room : le G V (e 18))
 (paid : le G cap (e 8)) (numeric : derives G (row (e 0) (e 1) Natural [a;g]))
 (known : derives G (Rows.rows W R V H (tj d C s (unary TSort a)) cap c h K x m)) :
 FormationChoice.selected G e tags d C s x g.
Proof.
 destruct world as [entry room tagger].
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 pose (original := and_left _ _ _ known).
 pose (decoration := and_right _ _ _ known).
 eapply (FormationChoice.Select _ _ _ _ _ _ _ _ c a m h).
 - apply and_intro.
   + exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ raw_room src
       (Resources.original _ _ env) (and_left _ _ _ original)).
   + apply and_intro; [exact numeric|].
     exact (Carry.ready _ _ _ _ _ _ _ _ raw_room (and_left _ _ _ decoration) tagger
       (and_right _ _ _ decoration)).
 - exact (Carriers.height _ _ _ _ _ _ _ dim (Resources.depth _ _ env) height_room
     (and_left _ _ _ (and_right _ _ _ original))).
 - exact (transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ original)) paid).
Qed.

Theorem at_rows G e tags W R V H d C s a g cap c h K x m y j n
 (world : Agreement.trace G e tags) (src : derives G (model W R (Succ W)))
 (dim : derives G (Depth.model V H)) (raw_room : le G W (e 0)) (height_room : le G V (e 18))
 (paid : le G cap (e 8)) (numeric : derives G (row (e 0) (e 1) Natural [a;g]))
 (depth : derives G (row (e 0) (e 1) Natural [d;n]))
 (known : derives G (Rows.rows W R V H (tj d C s (unary TSort a)) cap c h K x m))
 (independent : FormationChoice.selected G e tags d C s y j) :
 derives G (And (Eq x y) (Eq g j)).
Proof.
 exact (FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world depth
   (promote _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ world src dim raw_room height_room paid numeric known)
   independent).
Qed.
Print Assumptions at_rows.
