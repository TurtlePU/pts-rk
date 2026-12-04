(** A single finite token distinguishes every erased sort from an
    unrestricted fresh type variable. Its proof observes only the marker
    in the first field of the manuscript's Church tuple. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCallSyntax ArithmeticOrderDeductions.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases VariableCut.
From ManuscriptArithmeticTerminal Require Import ObserverRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Local Abbreviation nil_code := (atom GEmpty).
Local Abbreviation z := (atom NZero).
Local Abbreviation singleton x := (pair_term x nil_code).
Local Abbreviation apply_to := (binary TApp).
Local Abbreviation fresh := (unary TVar (nc 0)).
Fixpoint ignored n q := match n with 0=>q | S n=>pair_term nil_code (ignored n q) end.
Fixpoint apply_fields f (us:list term) := match us with []=>f|u::us=>apply_fields (apply_to f u) us end.
Definition first_token := pair_term (singleton z) (ignored 4 z).
Definition probe := pair_term (singleton first_token) z.
Definition tuple A a extras := binary TLam A (apply_fields (apply_to fresh (unary TSort a)) extras).

Record sees a E t q := sight {
 witness : term;
 checked : known (invoke Tree [a;E;t;q;witness])
}.
Arguments sight {_ _ _ _} _ _.
Arguments witness {_ _ _ _} _.
Arguments checked {_ _ _ _} _.

Definition ignore_fields a E us q : forall f, sees a E f (ignored (length us) q) ->
 sees a E (apply_fields f us) q.
Proof.
 induction us as [|u us IH]; intros f p; [exact p|].
 apply IH. destruct p as [d F].
 exact (sight _ (ObserverRows.app a E f u (ignored (length us) q) nil_code d nil_code
        F nil_domain (nil_args a E u))).
Defined.

Definition marker a E A b c d e : sees a E (tuple A a [b;c;d;e]) probe.
Proof.
 pose (xs:=singleton first_token); pose (inner:=binary GExtend E xs).
 pose (F:=variable_zero a inner first_token (at_zero E xs first_token (in_head first_token nil_code))).
 pose (sort:=sort_leaf a inner).
 pose (arg:=cons_args _ _ _ _ _ _ _ sort (nil_args a inner (unary TSort a))).
 pose (L:=ObserverRows.app a inner fresh (unary TSort a) (ignored 4 z) (singleton z)
              (atom CVar) (singleton (atom CSort)) F (cons_domain _ _ ground nil_domain) arg).
 destruct (ignore_fields a inner [b;c;d;e] z _ (sight _ L)) as [out body].
 exact (sight _ (ObserverRows.lambda a E A _ xs z out body)).
Defined.

Definition sort_tag a E A b c d e G V R m H
 (M : derives G (ObservationProgram.model V R m H))
 (N : derives G (fact R m Natural [nc 0;Zero]))
 (B : derives G (Le (reserve (checked (marker a E A b c d e))) V)) :
 derives G (observes V H a E (tuple A a [b;c;d;e]) probe (witness (marker a E A b c d e))).
Proof. exact (realize (checked (marker a E A b c d e)) M N B). Defined.

Definition empty_member G V R m H q Z
 (M : derives G (ObservationProgram.model V R m H))
 (I : derives G (fact H (Succ V) Maximum [nil_code;q])) : derives G Z.
Proof.
 eapply (cases_for _ _ member_group _ _ _ _ _ _ _ M I).
 cbn [members branches]; repeat split; unfold branch; apply false_elim.
 all: eapply ArithmeticTreeDeductions.pair_small with (i:=26); [lia|read_field 0].
Defined.

Definition fresh_impossible G W V R H E a q d Z
 (Raw : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M : derives G (ObservationProgram.model V R (Succ W) H))
 (N : derives G (fact R (Succ W) Natural [nc 0;Zero]))
 (O : derives G (observes V H a (binary GExtend E nil_code) fresh q d)) : derives G Z.
Proof.
 pose proof (VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ Raw M N O) as L.
 eapply empty_member; [exact M|eapply newest; [exact M|exact L]].
Defined.

Print Assumptions sort_tag.
Print Assumptions fresh_impossible.
