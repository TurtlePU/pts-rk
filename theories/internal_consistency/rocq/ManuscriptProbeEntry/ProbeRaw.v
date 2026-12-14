(** Original checker rows needed when applying a Bottom inhabitant to the
    fresh variable. All the arguments and the required raw width are closed. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNumericConstructors ArithmeticTypedSourceProductGrade ArithmeticShiftConstructors ArithmeticLookupConstructors
 ArithmeticSubstitutionConstructors ArithmeticSerializationBounds ArithmeticSerializationStructural ArithmeticSerializationAtoms
 ArithmeticFactTransport ArithmeticNumeralDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
From ManuscriptArithmeticTerminal Require ObserverRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation one := (Succ Zero).
Local Abbreviation three := (Succ (Succ one)).
Local Abbreviation lit3 := (Succ (Add one one)).
Local Abbreviation limit := ArithmeticSerializationBounds.limit.
Definition fresh := var (nc 0).
Definition U := sort (nc 0).
Definition requests := [invoke Natural [nc 0;Zero];invoke Positive [nc 1;one];invoke Positive [nc 3;lit3];
 invoke Natural [nc 3;lit3];invoke Maximum [one;Zero;one];limit empty;limit (nc 0);limit fresh;
 invoke Shift [Zero;U;U];invoke Lookup [probe_types;Zero;U];invoke Substitute [Zero;fresh;fresh;fresh]].
Definition width := ObserverRows.sum requests.
Local Ltac pay i := eapply transitive;[exact (ObserverRows.at_sum requests i _)|assumption].
Definition facts W R := And (fact R (Succ W) Natural [nc 0;Zero])
 (And (fact R (Succ W) Natural [nc 3;three]) (And (fact R (Succ W) Maximum [one;Zero;one])
 (And (fact R (Succ W) Lookup [probe_types;Zero;U]) (fact R (Succ W) Substitute [Zero;fresh;fresh;fresh])))).
Theorem construct G W R (raw:derives G (model W R (Succ W))) (room:derives G (Le width W)) :
 derives G (facts W R).
Proof.
 assert (num:derives G (fact R (Succ W) Natural [nc 0;Zero])) by
   (apply ArithmeticNumericConstructors.zero;[exact raw|pay 0]).
 assert (pos:derives G (fact R (Succ W) Positive [nc 1;one])) by
   (apply ArithmeticNumericConstructors.one;[exact raw|pay 1]).
 assert (odd:derives G (fact R (Succ W) Positive [nc 3;lit3])) by
   (exact (ArithmeticNumericConstructors.digit G true W R (nc 1) one raw pos ltac:(pay 2))).
 apply and_intro;[exact num|]. apply and_intro.
 - eapply (ArithmeticFactTransport.transport _ _ _ Natural [nc 3;lit3]);[|apply ArithmeticNumericConstructors.from_positive;[exact raw|exact odd|pay 3]].
   split;[apply eq_reflexivity|split;[apply ArithmeticEquality.successor, (ArithmeticNumeralDeductions.add 1 1)|exact tt]].
 - apply and_intro;[exact (ArithmeticTypedSourceProductGrade.maximum G false W R one Zero raw (zero _ _) ltac:(pay 4))|].
   apply and_intro.
   + apply ArithmeticLookupConstructors.zero;[exact raw| | |pay 9].
     * apply ArithmeticSerializationStructural.certificate_code;[exact raw|pay 5|].
       apply ArithmeticSerializationAtoms.atom_certificate;[exact raw|pay 5].
     * apply (ArithmeticShiftConstructors.copy G false W R Zero (nc 0) Zero);[exact raw|exact num|apply eq_reflexivity|pay 8].
   + apply ArithmeticSubstitutionConstructors.selected;[exact raw| |exact num|pay 10].
     apply ArithmeticSerializationStructural.certificate_code;[exact raw|pay 7|].
     apply ArithmeticSerializationStructural.unary_certificate;[exact raw|pay 7|].
     exact (ArithmeticSerializationAtoms.atom_certificate G NZero W R raw ltac:(pay 6)).
Qed.
Print Assumptions construct.
