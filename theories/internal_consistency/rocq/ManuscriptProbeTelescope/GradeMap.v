(** Grade lookups keep the same index and value under all common newer
    declarations. Old and new rows may live in different six-rule tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDiscreteOrder ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptProbeTelescope Require LookupMap.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation carries:= (LookupMap.carries Maximum).
Lemma start G V R m H X K (old:derives G(TypingProgram.model V R m H)):
 derives G(carries V H X K empty probe_grades).
Proof. apply LookupMap.pack;intros J f mv i g L. pose proof(mv _ old)as M;rewrite model_ren in M.
 eapply HeadFacts.empty_lookup;[exact M|exact L]. Qed.

Section Step.
Context G V R m H X S l K b C D a
 (old:derives G(TypingProgram.model V R m H))(dest:derives G(TypingProgram.model X S l K))
 (width:derives G(Le V b))(room:derives G(GradeSplice.space X b D a))(pre:derives G(carries V H X K C D)).
Lemma at_head g (L:derives G(lookup V H (ext C a) Zero g)):derives G(lookup X K (ext D a) Zero g).
Proof.
 pose proof (VariableContext.head_grade _ _ _ _ _ _ _ _ old L) as eqg.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [ext D a;Zero;a]);[|].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply ArithmeticEquality.symmetry,eqg|exact tt]]].
 - eapply (GradeSplice.install _ true b X S l K D a Zero g);[exact dest|exact room|apply zero| |apply eq_reflexivity].
   eapply transitive;[exact (Workspace.field _ _ _ _ _ 2 L)|exact width].
Qed.
Lemma at_next i g (L:derives G(lookup V H (ext C a) (Succ i) g)):derives G(lookup X K (ext D a) (Succ i) g).
Proof.
 pose proof (VariableContext.tail_grade _ _ _ _ _ _ _ _ _ old L) as child.
 eapply (GradeSplice.install _ false b X S l K D a i g);[exact dest|exact room| | |eapply LookupMap.use;[exact pre|exact child]].
 - eapply transitive;[exact (Workspace.field _ _ _ _ _ 1 child)|exact width].
 - eapply transitive;[exact (Workspace.field _ _ _ _ _ 2 child)|exact width].
Qed.
End Step.
Local Ltac transfer mv orig law result:=pose proof(mv _ orig)as result;rewrite law in result.
Lemma one G V R m H X S l K b C D a i g
 (old:derives G(TypingProgram.model V R m H))(dest:derives G(TypingProgram.model X S l K))
 (width:derives G(Le V b))(room:derives G(GradeSplice.space X b D a))(pre:derives G(carries V H X K C D))
 (L:derives G(lookup V H (ext C a) i g)):derives G(lookup X K (ext D a) i g).
Proof.
 eapply (LookupMap.by_index _ _ _ _ _ _ _ _ _ _ L);
 [intros J f mv F|intros J f mv j F].
 all:unfold ext in *;rewrite !ArithmeticBinaryConstructors.binary_rename in F|-*;
 transfer mv old model_ren o;transfer mv dest model_ren d;transfer mv room GradeSplice.space_ren r.
 - eapply at_head;[exact o|exact d|exact(mv _ width)|exact r|exact F].
 - transfer mv pre LookupMap.carries_ren p;eapply at_next;[exact o|exact d|exact(mv _ width)|exact r|exact p|exact F].
Qed.
Theorem lift G V R m H X S l K b C D a
 (old:derives G(TypingProgram.model V R m H))(dest:derives G(TypingProgram.model X S l K))
 (width:derives G(Le V b))(room:derives G(GradeSplice.space X b D a))(pre:derives G(carries V H X K C D)):
 derives G(carries V H X K (ext C a) (ext D a)).
Proof.
 apply LookupMap.pack;intros J f mv i g F;unfold ext in *;rewrite !ArithmeticBinaryConstructors.binary_rename in F|-*.
 transfer mv old model_ren o;transfer mv dest model_ren d;transfer mv room GradeSplice.space_ren r;transfer mv pre LookupMap.carries_ren p.
 eapply one;[exact o|exact d|exact(mv _ width)|exact r|exact p|exact F].
Qed.
Print Assumptions start.
Print Assumptions lift.
