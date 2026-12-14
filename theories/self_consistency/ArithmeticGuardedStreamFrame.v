(** Store the actual source location of each captured return. The bound
    comes from accepted typing, numeral and history rows and the tables
    selected for the same original application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticAuxiliaryTypingConstructors ArithmeticDiscreteOrder ArithmeticHereditaryNormalSetup ArithmeticCapturedLowerEntry ArithmeticGuardedMixedChain
 ArithmeticGuardedCapturedStream ArithmeticGuardedReturnStream ArithmeticTableAppend ArithmeticBoundedDigits ArithmeticDigitBounds.
Module ArithmeticGuardedStreamFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation link:=ArithmeticGuardedMixedChain.link. Local Abbreviation rn:=rename_term.
Local Abbreviation width:=ArithmeticGuardedReturnStream.width. Local Abbreviation room:=ArithmeticGuardedReturnStream.room.
Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Definition fields Q (s:nat->term) body:=[syntax_bound Q;syntax_table Q;normal_bound Q;normal_table Q;
 s 0;s 1;s 2;s 3;s 4;s 5;s 6;s 7;s 8;s 9;s 10;body].
Definition model_fields Q limit:=And (Le (syntax_bound Q) limit) (And (Le (normal_bound Q) limit)
 (And (Le (syntax_table Q) limit) (Le (normal_table Q) limit))).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition row_bound G Q s b x h y d limit m (range:derives G (model_fields Q limit))
 (physical:derives G (ArithmeticCapturedLowerEntry.row Q s b x h y d)):
 derives G (Le (nth m (fields Q s b) Zero) limit).
Proof.
 pose (norm:=and_left _ _ _ (and_right _ _ _ range)). pose (syntax:=and_left _ _ _ range).
 pose (arg:=and_left _ _ _ (and_left _ _ _ physical)).
 pose (body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ physical)))).
 pose (result:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ physical)))))).
 pose (targ:=fun ix=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [s 0;s 1;s 2;s 3] ix arg) norm).
 pose (tbody:=fun ix=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing _ ix body) norm).
 pose (tret:=fun ix=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing _ ix result) norm).
 assert (n0:derives G (fact (syntax_table Q)(Succ(syntax_bound Q)) Natural [s 7;s 8])) by field physical.
 assert (n1:derives G (fact (syntax_table Q)(Succ(syntax_bound Q)) Natural [s 9;s 10])) by field physical.
 pose (sg:=fun ix=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [s 7;s 8] ix n0)) syntax).
 pose (sc:=fun ix=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [s 9;s 10] ix n1)) syntax).
 assert (out:derives G (Le (s 5) limit)).
 { eapply transitive;[|exact norm];apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [s 0;s 5] 1 ltac:(field physical)). }
 unfold fields;do 16 (destruct m as [|m];[cbn [nth];first [field range|exact (targ 0)|exact (targ 1)|exact (targ 2)|exact (targ 3)|
 exact (tbody 3)|exact out|exact (tret 2)|exact (sg 0)|exact (sg 1)|exact (sc 0)|exact (sc 1)|exact (tbody 2)]|]).
 destruct m;apply zero.
Defined.
Section Actual.
Context (G:list formula) (k l i j:term) (e:link G k l i j) (n D V u z limit:term)
 (ev:derives G (ArithmeticGuardedCapturedStream.evidence _ _ _ _ _ e n D V u z limit)).
Let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e. Let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e.
Let b:=ArithmeticGuardedMixedChain.body1 _ _ _ _ _ e.
Let range:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ev)))).
Let physical:=ArithmeticGuardedMixedChain.second _ _ _ _ _ e.
Definition value m:=nth m (fields Q s b) Zero.
Definition bounded m:derives G (Le (value m) limit).
Proof. exact (row_bound _ _ _ _ _ _ _ _ _ _ range physical). Defined.
Definition fits start m:derives G (Le (Succ (value m)) (Exp (width (Succ limit) start))).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone|apply ArithmeticExponentLaws.lower].
 eapply transitive;[apply successor_right,bounded|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition push start pos (codes:nat->term) m:=ArithmeticTableAppend.append (codes m)(width (Succ limit) start) (Succ pos) (value m).
Definition append start pos codes m (space:derives G (room (codes m)(width (Succ limit) start)(Succ pos))):
 derives G (And (room (push start pos codes m)(width (Succ limit) start)(Succ(Succ pos)))
 (dg (push start pos codes m)(width (Succ limit) start)(Succ pos)(value m))).
Proof. apply and_intro;[apply ArithmeticTableAppend.append_range|apply ArithmeticTableAppend.append_digit];first [exact space|apply fits]. Defined.
Definition preserve start pos codes m index old (paid:derives G (Le (Succ index) (Succ pos)))
 (digit:derives G (dg (codes m)(width (Succ limit) start) index old)):
 derives G (dg (push start pos codes m)(width (Succ limit) start) index old).
Proof. apply ArithmeticTableAppend.old_digit;assumption. Defined.
End Actual.
End ArithmeticGuardedStreamFrame.
Print Assumptions ArithmeticGuardedStreamFrame.append.
