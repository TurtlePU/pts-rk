(** The witness requested during reverse induction is an ordinary
    substitution and a finite greedy history. Its endpoint is free. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroSelection ArithmeticSourceStageSelection ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDiscreteOrder
 ArithmeticNormalHistoryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticParallelPassObservation ArithmeticGuardedJointHistorySyntax.
Module ArithmeticGuardedJointHistorySupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition request p i b a:=exists_block 3 (box p)(data (ren (fun j=>3+j)p)(up 3 i)(up 3 b)(up 3 a)(Var 2)(Var 1)(Var 0)).
Lemma data_ext p q i b a t u L (h:forall j,p j=q j):data p i b a t u L=data q i b a t u L.
Proof. unfold data,body_digit,arg_digit;repeat rewrite h;reflexivity. Qed.
Lemma request_ext p q i b a (h:forall j,p j=q j):request p i b a=request q i b a.
Proof. unfold request,box;rewrite (h 2),(h 4),(h 6),(h 8);f_equal;apply data_ext;intro j;unfold ren;rewrite h;reflexivity. Qed.
Lemma request_ren p i b a f:rename_formula f (request p i b a)=request (ren f p)(rn f i)(rn f b)(rn f a).
Proof. unfold request;rewrite block_rename,data_ren,box_ren,!up_rename;f_equal;apply data_ext;intro j;apply up_rename. Qed.
Definition build G p i b a t u L (d:derives G (data p i b a t u L)):derives G (request p i b a).
Proof.
 pose (s:=fun j:nat=>match j with 0=>L|1=>u|_=>t end).
 pose (d3:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ d))).
 pose (h:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ d3)))).
 unfold request;eapply (ArithmeticWitnessAssignments.witnesses G 3 _ _ s).
 - intros [|[|[|j]]] hj;unfold s,box;try lia.
   + eapply transitive;[exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ h)|ArithmeticFusedZeroSelection.pick].
   + eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h))|ArithmeticFusedZeroSelection.pick].
   + eapply transitive;[exact (ArithmeticDiscreteOrder.reflects G t (p 6)(field_bound G (p 7)(Succ(p 6)) Substitute [Zero;a;b;t] 3 (and_left _ _ _ d3)))|ArithmeticFusedZeroSelection.pick].
 - rewrite data_sub,!ArithmeticLocalAssignments.assign_up,(data_ext _ p _ _ _ _ _ _ (fun j=>ArithmeticLocalAssignments.assign_up 3 s (p j)));exact d.
Qed.
Definition open_rows G p i b a goal (r:derives G (request p i b a))
 (go:forall J f,mv G J f->forall t u L,derives J (data (ren f p)(rn f i)(rn f b)(rn f a)t u L)->derives J (rename_formula f goal)):derives G goal.
Proof. unfold request in r;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 apply (go _ _ (ArithmeticFusedZeroFrameWitnesses.raised 3 (box p) G _)(Var 2)(Var 1)(Var 0));apply here.
Defined.
Definition service G (p:nat->term):=forall J f,mv G J f->forall i b a,derives J (Le i (rn f (p 1)))->
 derives J (body_digit (ren f p)i b)->derives J (arg_digit (ren f p)i a)->derives J (request (ren f p)i b a).
Definition raised G p J f (m:mv G J f)(v:service G p):service J (ren f p).
Proof.
 intros K g more i b a bound db da;pose (fg:=fun j=>g(f j));assert (eqp:forall j,ren g (ren f p) j=ren fg p j) by (intro j;apply rename_term_comp).
 rewrite (request_ext _ _ _ _ _ eqp);eapply (v K fg (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
 - change (derives K (Le i (ren fg p 1)));rewrite <-(eqp 1);exact bound.
 - unfold body_digit in *;rewrite <-(eqp 3),<-(eqp 2);exact db.
 - unfold arg_digit in *;rewrite <-(eqp 5),<-(eqp 4);exact da.
Defined.
End ArithmeticGuardedJointHistorySupply.
Print Assumptions ArithmeticGuardedJointHistorySupply.build.
