(** The weakened operand classifier may be written in the shift receiver.
    Only the source six-rule variable's lookup uses the smallest raw table. *)
From ManuscriptPassTelescope Require Export LookupBanks.
From ManuscriptPassDeleted Require SelectedLookup DeletedIndex.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
  ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation invariant e k D A:=(SelectedLookup.invariant (e 0) (e 1) (e 10) (e 11) k D A).
Local Lemma point G e k D C A A' h (b:banks G e) (prior:derives G (invariant e k D A))
  (shifted:derives G (rows e 8 Shift [Zero;A;A'])) (outer:derives G (rows e 0 Lookup [ext D C;Succ k;h])) :
  derives G (rows e 10 Shift [Succ k;A';h]).
Proof.
  eapply (VariableContext.tail_type _ _ _ _ _ _ _ _ (model_at b 0 ltac:(simpl;auto)) outer).
  intros J f mv t l lift.
  pose (s:=move _ _ _ _ mv b). pose (inc:=sz _ _ s).
  pose (send:=fun op xs (r:derives J (rows (act f e) 0 op xs)) =>
    copy J _ s 0 8 ltac:(simpl;auto) ltac:(simpl;tauto) inc op xs r).
  pose proof (mv _ prior) as inv;rewrite SelectedLookup.invariant_ren in inv.
  pose proof (mv _ shifted) as sh;unfold rows in sh;rewrite fact_rename in sh.
  pose proof (mv _ outer) as old;unfold rows in old;rewrite fact_rename in old;cbn [map rename_term] in old;
    unfold ext in old;rewrite ArithmeticBinaryConstructors.binary_rename in old.
  unfold rows;rewrite fact_rename;cbn [map rename_term].
  exact (DeletedIndex.lift J _ _ _ _ _ _ _ _ _ _ _ (model_at s 8 ltac:(simpl;tauto))
    (model_at s 10 ltac:(simpl;tauto)) (writing s) (send Lookup _ l) (send Lookup _ old) sh
    (SelectedLookup.use _ _ _ _ _ _ _ _ _ inv l)).
Qed.
Theorem extend G e k D C A A' (b:banks G e) (prior:derives G (invariant e k D A))
  (shifted:derives G (rows e 8 Shift [Zero;A;A'])) : derives G (invariant e (Succ k) (ext D C) A').
Proof.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?F::?L) _=>pose(mv:=ltac:(intros X x;apply under,ArithmeticBoundedQuantifierBlocks.push,x):
    ArithmeticSourceModelWitnesses.extends G (F::L) (fun i=>1+i)) end.
  pose proof (mv _ prior) as inv;rewrite SelectedLookup.invariant_ren in inv.
  pose proof (mv _ shifted) as a;unfold rows in a;rewrite fact_rename in a.
  unfold ArithmeticClauseFormula.up,ext;rewrite ArithmeticBinaryConstructors.binary_rename.
  exact (point _ _ _ _ _ _ _ (Var 0) (move _ _ _ _ mv b) inv a (here _ _)).
Qed.
Print Assumptions extend.
