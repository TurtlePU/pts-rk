(** Original dependent lookup shifts the declaration once on a head lookup,
    and shifts the stored type from the preceding lookup on a successor.
    Both shifts are reused verbatim when the oldest declaration is added. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticLookupConstructors
 ArithmeticModelCarrier ArithmeticNormalLookupValues.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptProbeTelescope Require LookupMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend. Local Abbreviation carries:=(LookupMap.carries Lookup).
Local Abbreviation look W R C i u:=(fact R (Succ W) Lookup [C;i;u]).
Local Abbreviation wr W R t:=(fact R (Succ W) Code [t]).
Local Abbreviation rn:=rename_term.
Lemma start G W R Y S (M:derives G(model W R(Succ W))):derives G(carries W R Y S HeadFacts.empty HeadFacts.probe_types).
Proof. apply LookupMap.pack;intros J f mv i u L;pose proof(mv _ M)as O;rewrite model_rename in O.
 apply false_elim;eapply ArithmeticNormalLookupValues.empty_lookup;[exact O|exact L]. Qed.
Definition space W Y b D A:=And (Le W b) (And (Le (ext D A) b) (Le (Workspace.price b) Y)).
Lemma space_ren W Y b D A f:rename_formula f (space W Y b D A)=space (rn f W)(rn f Y)(rn f b)(rn f D)(rn f A).
Proof. unfold space,ext,Workspace.price;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Section Step.
Context G W R Y S b C D A (old:derives G(model W R(Succ W)))(dest:derives G(model Y S(Succ Y)))
 (room:derives G(space W Y b D A))(pre:derives G(carries W R Y S C D))
 (prefix:derives G(wr Y S D))(decl:derives G(wr Y S A)).
Local Lemma wide:derives G(Le W Y).
Proof. eapply transitive;[exact(and_left _ _ _ room)|]. eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(and_right _ _ _ (and_right _ _ _ room))]. Qed.
Local Lemma fee i u (L:derives G(look W R (ext C A) i u)):derives G(Le (invoke Lookup [ext D A;i;u]) Y).
Proof.
 pose (a:=fun k=>nth k [ext D A;i;u] Zero).
 pose proof (Workspace.pay G (invoke Lookup [Var 0;Var 1;Var 2]) a b ltac:(vm_compute;lia)) as bound.
 eapply transitive;[|exact(and_right _ _ _ (and_right _ _ _ room))]. rewrite ArithmeticCallSyntax.invoke_subst in bound;apply bound.
 intros [|[|[|j]]];unfold a;cbn [nth];first [exact (and_left _ _ _ (and_right _ _ _ room))|destruct j;apply zero|
 eapply transitive;[exact (Workspace.field _ _ _ _ _ 1 L)|exact(and_left _ _ _ room)]|
 eapply transitive;[exact (Workspace.field _ _ _ _ _ 2 L)|exact(and_left _ _ _ room)]].
Qed.
Lemma at_head u (L:derives G(look W R (ext C A) Zero u)):derives G(look Y S (ext D A) Zero u).
Proof. apply ArithmeticLookupConstructors.zero;[exact dest|exact prefix| |exact(fee _ _ L)].
 eapply ArithmeticModelCarrier.original_fact;[exact wide|exact old|exact dest|eapply VariableContext.head_type;[exact old|exact L]]. Qed.
Lemma at_next i u (L:derives G(look W R (ext C A) (Succ i) u)):derives G(look Y S (ext D A) (Succ i) u).
Proof.
 pose (paid:=fee _ _ L).
 eapply (VariableContext.tail_type _ _ _ _ _ _ _ _ old L);intros J f mv t child shift.
 unfold ext in *;rewrite fact_rename;cbn [map rn];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ pre)as M;rewrite LookupMap.carries_ren in M.
 pose proof(mv _ dest)as dst;rewrite model_rename in dst.
 apply (ArithmeticLookupConstructors.successor _ _ _ _ _ _ t).
 - exact dst.
 - pose proof(mv _ decl)as P;rewrite fact_rename in P;exact P.
 - eapply LookupMap.use;[exact M|exact child].
 - pose proof(mv _ old)as src;rewrite model_rename in src.
   eapply ArithmeticModelCarrier.original_fact;[exact(mv _ wide)|exact src|exact dst|exact shift].
 - pose proof(mv _ paid)as P;cbn [rename_formula] in P;rewrite ArithmeticCallSyntax.invoke_rename in P;
   cbn [map rn] in P;rewrite ArithmeticBinaryConstructors.binary_rename in P;exact P.
Qed.
End Step.
Local Ltac transfer mv h lemma0 name:=pose proof(mv _ h)as name;rewrite lemma0 in name.
Lemma one G W R Y S b C D A i u (old:derives G(model W R(Succ W)))(dest:derives G(model Y S(Succ Y)))
 (room:derives G(space W Y b D A))(pre:derives G(carries W R Y S C D))
 (prefix:derives G(wr Y S D))(decl:derives G(wr Y S A))(L:derives G(look W R (ext C A) i u)):
 derives G(look Y S (ext D A) i u).
Proof.
 eapply (LookupMap.by_index _ _ _ _ _ _ _ _ _ _ L);[intros J f mv F|intros J f mv j F].
 all:unfold ext in *;rewrite !ArithmeticBinaryConstructors.binary_rename in F|-*;
 transfer mv old model_rename o;transfer mv dest model_rename d;transfer mv room space_ren r.
 - transfer mv prefix fact_rename p;eapply at_head;[exact o|exact d|exact r|exact p|exact F].
 - transfer mv pre LookupMap.carries_ren p;transfer mv decl fact_rename a;
   eapply at_next;[exact o|exact d|exact r|exact p|exact a|exact F].
Qed.
Theorem lift G W R Y S b C D A (old:derives G(model W R(Succ W)))(dest:derives G(model Y S(Succ Y)))
 (room:derives G(space W Y b D A))(pre:derives G(carries W R Y S C D))
 (prefix:derives G(wr Y S D))(decl:derives G(wr Y S A)):derives G(carries W R Y S (ext C A)(ext D A)).
Proof.
 apply LookupMap.pack;intros J f mv i u L;unfold ext in *;rewrite !ArithmeticBinaryConstructors.binary_rename in L|-*.
 transfer mv old model_rename o;transfer mv dest model_rename d;transfer mv room space_ren r;transfer mv pre LookupMap.carries_ren p;
 transfer mv prefix fact_rename ctx;transfer mv decl fact_rename a.
 eapply one;[exact o|exact d|exact r|exact p|exact ctx|exact a|exact L].
Qed.
Print Assumptions start.
Print Assumptions lift.
