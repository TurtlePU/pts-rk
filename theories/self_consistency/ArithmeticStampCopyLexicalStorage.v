(** The two raw operations and the produced copy use one destination pair
    of selected and guarded observers. The argument depth and original body
    and argument rank observers are kept separately. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticOffsetShiftProgram ArithmeticStampCopyProgram ArithmeticSelectedGapStorage ArithmeticGuardedShiftStorage ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyLexicalStorage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Definition arg (p:fs) j g i:=match i with 0=>p 22|1=>p 23|2=>p 24|3=>p 25|7=>j|8=>g|11=>p 29|12=>p 30|13=>p 31|14=>p 32|15=>p 33|_=>p i end.
Definition width (p:fs):=Add (p 4) (p 20).
Definition scalar (p:fs):=Add (Add (p 19) (p 4)) (Add (p 0) (width p)).
Definition rows_cost p:=let w:=scalar p in Add (ArithmeticSelectedStampProgram.query w w w w w) (ArithmeticGuardedStampProgram.query w w w).
Definition capacity p:=Add (ArithmeticGuardedShiftStorage.capacity (arg p Zero Zero)) (Add (ArithmeticSelectedGapStorage.cost (arg p Zero (p 0))) (rows_cost p)).
Definition shifted (p:fs) j x:=ArithmeticOffsetShiftProgram.fact (p 6) (Succ(p 4)) Zero j (p 17) x.
Definition replaced (p:fs) k x t u:=raw (p 5) (Succ(p 4)) Substitute [k;x;t;u].
Definition copied (p:fs) k t l a:=ArithmeticStampCopyProgram.copied (p 21) (p 20) (p 18) k t l a.
Definition sourceG (p:fs) n t l:=ArithmeticGuardedStampProgram.guarded (p 15) (p 11) n t l.
Definition sourceS (p:fs) n i t l g:=ArithmeticSelectedStampProgram.selected (p 12) (p 11) n i t l g.
Definition targetG (p:fs) j u a:=ArithmeticGuardedStampProgram.guarded (p 16) (p 9) (Add (p 19) j) u a.
Definition targetS (p:fs) j i u a g:=ArithmeticSelectedStampProgram.selected (p 10) (p 9) (Add (p 19) j) i u a g.
Record tables G (p:fs):=Tables {
 body_rank:derives G (ArithmeticRankedRedexCases.model_at p);
 arg_rank:derives G (ArithmeticRankedRedexCases.model_at (arg p Zero Zero));
 arg_stamp:derives G (ArithmeticRankedRedexCases.entry (arg p Zero Zero) (p 26) (p 19) (p 17) (p 18) (p 27) (p 28));
 arg_guard:derives G (ArithmeticGuardedStampProgram.guarded (p 33) (p 29) (p 19) (p 17) (p 18));
 syntax:derives G (ArithmeticCheckerFacts.model (p 4) (p 5) (Succ(p 4)));
 offset:derives G (ArithmeticOffsetShiftProgram.model (p 4) (p 5) (Succ(p 4)) (p 6) (Succ(p 4)));
 body_syntax:derives G (ArithmeticCheckerFacts.model (p 13) (p 14) (Succ(p 13)));
 body_select:derives G (ArithmeticSelectedStampProgram.model (p 11) (p 14) (Succ(p 13)) (p 12));
 body_guard:derives G (ArithmeticGuardedStampProgram.model (p 11) (p 12) (Succ(p 11)) (p 15));
 arg_syntax:derives G (ArithmeticCheckerFacts.model (p 31) (p 32) (Succ(p 31)));
 arg_select:derives G (ArithmeticSelectedStampProgram.model (p 29) (p 32) (Succ(p 31)) (p 30));
 arg_gmodel:derives G (ArithmeticGuardedStampProgram.model (p 29) (p 30) (Succ(p 29)) (p 33));
 copy_syntax:derives G (ArithmeticCheckerFacts.model (p 34) (p 35) (Succ(p 34)));
 copy_model:derives G (ArithmeticStampCopyProgram.model (p 20) (p 35) (Succ(p 34)) (p 21));
 select:derives G (ArithmeticSelectedStampProgram.model (p 9) (p 5) (Succ(p 4)) (p 10));
 guard:derives G (ArithmeticGuardedStampProgram.model (p 9) (p 10) (Succ(p 9)) (p 16));
 room:derives G (Le (capacity p) (p 9));
 advance:forall K f,ext G K f->forall j x y,derives K (Le (Succ j) (ren f p 0))->derives K (shifted (ren f p) j x)->derives K (raw (ren f p 5) (Succ(ren f p 4)) Shift [Zero;x;y])->derives K (shifted (ren f p) (Succ j) y)
}.
Arguments body_rank {G p} _.
Arguments arg_rank {G p} _.
Arguments arg_stamp {G p} _.
Arguments arg_guard {G p} _.
Arguments syntax {G p} _.
Arguments offset {G p} _.
Arguments body_syntax {G p} _.
Arguments body_select {G p} _.
Arguments body_guard {G p} _.
Arguments arg_syntax {G p} _.
Arguments arg_select {G p} _.
Arguments arg_gmodel {G p} _.
Arguments copy_syntax {G p} _.
Arguments copy_model {G p} _.
Arguments select {G p} _.
Arguments guard {G p} _.
Arguments room {G p} _.
Arguments advance {G p} _.
Definition lift G p K f (v:ext G K f) (T:tables G p):tables K (ren f p).
Proof.
 constructor.
 - pose proof (v _ (body_rank T)) as z;unfold ArithmeticRankedRedexCases.model_at in z;rewrite ArithmeticRankedRedexProgram.model_rename in z;exact z.
 - pose proof (v _ (arg_rank T)) as z;unfold ArithmeticRankedRedexCases.model_at in z;rewrite ArithmeticRankedRedexProgram.model_rename in z;exact z.
 - pose proof (v _ (arg_stamp T)) as z;unfold ArithmeticRankedRedexCases.entry in z;rewrite ArithmeticRankedRedexProgram.fact_rename in z;exact z.
 - pose proof (v _ (arg_guard T)) as z;rewrite ArithmeticGuardedStampProgram.guarded_rename in z;exact z.
 - pose proof (v _ (syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z.
 - pose proof (v _ (offset T)) as z;rewrite ArithmeticOffsetShiftProgram.model_rename in z;exact z.
 - pose proof (v _ (body_syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z.
 - pose proof (v _ (body_select T)) as z;rewrite ArithmeticSelectedStampProgram.model_rename in z;exact z.
 - pose proof (v _ (body_guard T)) as z;rewrite ArithmeticGuardedStampProgram.model_rename in z;exact z.
 - pose proof (v _ (arg_syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z.
 - pose proof (v _ (arg_select T)) as z;rewrite ArithmeticSelectedStampProgram.model_rename in z;exact z.
 - pose proof (v _ (arg_gmodel T)) as z;rewrite ArithmeticGuardedStampProgram.model_rename in z;exact z.
 - pose proof (v _ (copy_syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z.
 - pose proof (v _ (copy_model T)) as z;rewrite ArithmeticStampCopyProgram.model_rename in z;exact z.
 - pose proof (v _ (select T)) as z;rewrite ArithmeticSelectedStampProgram.model_rename in z;exact z.
 - pose proof (v _ (guard T)) as z;rewrite ArithmeticGuardedStampProgram.model_rename in z;exact z.
 - exact (v _ (room T)).
 - intros J h w j x y B O E;unfold shifted,ren in O,E,B|-*;repeat rewrite rename_term_comp in O;repeat rewrite rename_term_comp in E;repeat rewrite rename_term_comp in B;repeat rewrite rename_term_comp;exact (advance T J _ (ArithmeticRankedOccurrenceInduction.compose G K J f h v w) j x y B O E).
Defined.
Local Ltac summand:=first [apply reflexive|match goal with |-derives _ (Le _ (Add ?l ?r))=>first [eapply transitive with (t:=l);[summand|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive with (t:=r);[summand|apply ArithmeticDigitBounds.extend_left]] end].
Definition sized G p (T:tables G p):derives G (Le (rows_cost p) (p 9)).
Proof. eapply transitive with (t:=capacity p);[unfold capacity;summand|exact (room T)]. Defined.
Definition guard_tables G p j (T:tables G p):ArithmeticGuardedShiftStorage.tables G (arg p j Zero).
Proof. constructor;first [exact (arg_rank T)|exact (offset T)|exact (select T)|exact (arg_select T)|exact (arg_syntax T)|exact (syntax T)|exact (arg_gmodel T)|exact (guard T)|eapply transitive;[unfold capacity;apply ArithmeticAdditionCancellation.extend_right|exact (room T)]]. Defined.
Definition gap_tables G p j g (T:tables G p) (B:derives G (Le g (p 0))):ArithmeticSelectedGapStorage.tables G (arg p j g).
Proof.
 constructor;[exact (offset T)|exact (select T)|].
 assert (sb:derives G (Le (ArithmeticSelectedGapStorage.scalar (arg p j g)) (ArithmeticSelectedGapStorage.scalar (arg p Zero (p 0)))))
 by (unfold ArithmeticSelectedGapStorage.scalar;apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone;exact B).
 eapply transitive;[|exact (room T)];eapply transitive with (t:=ArithmeticSelectedGapStorage.cost (arg p Zero (p 0)));[|unfold capacity;summand].
 unfold ArithmeticSelectedGapStorage.cost,ArithmeticSelectedStampProgram.query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [exact sb|apply reflexive].
Defined.
End ArithmeticStampCopyLexicalStorage.
Print Assumptions ArithmeticStampCopyLexicalStorage.gap_tables.
