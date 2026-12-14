(** Inserting one grade into an arbitrary open telescope. The two projections
    preserve the index below the cutoff and increment it above the cutoff.
    A retained binder extends both grade lists in the same six-rule receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticSortedLookupExtension
 ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticUniversalBlocks
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticEquality
 ArithmeticIndexBump ArithmeticFactTransport ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptProbeTelescope Require LookupMap GradeMap.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWeakening Require YoungerLookup Conversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation ext:=TypingProgram.extend.
Definition branches X K D k i g:=And (Imp(Le(Succ i)k)(lookup X K D i g))
 (Imp(Le k i)(lookup X K D(Succ i)g)).
Definition point V H X K C D k i g:=Imp(lookup V H C i g)(branches X K D k i g).
Definition mapped V H X K C D k:=ArithmeticBoundedQuantifierBlocks.alls 2 V
 (point(up 2 V)(up 2 H)(up 2 X)(up 2 K)(up 2 C)(up 2 D)(up 2 k)(Var 1)(Var 0)).
Lemma small V H X K C D k:bounded(mapped V H X K C D k).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|].
 apply bounded_and;apply bounded_imp;[constructor|apply fact_bounded|constructor|apply fact_bounded]. Qed.
Lemma point_ren V H X K C D k i g f:rename_formula f(point V H X K C D k i g)=
 point(rn f V)(rn f H)(rn f X)(rn f K)(rn f C)(rn f D)(rn f k)(rn f i)(rn f g).
Proof. unfold point,branches,lookup;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_sub V H X K C D k i g s:subst_formula s(point V H X K C D k i g)=
 point(subst_term s V)(subst_term s H)(subst_term s X)(subst_term s K)(subst_term s C)(subst_term s D)(subst_term s k)(subst_term s i)(subst_term s g).
Proof. unfold point,branches,lookup;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma mapped_ren V H X K C D k f:rename_formula f(mapped V H X K C D k)=
 mapped(rn f V)(rn f H)(rn f X)(rn f K)(rn f C)(rn f D)(rn f k).
Proof. unfold mapped;rewrite ArithmeticBoundedClauseSyntax.all_block_rename.
 rewrite point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma read G V H X K C D k i g(P:derives G(mapped V H X K C D k))(L:derives G(lookup V H C i g)):
 derives G(branches X K D k i g).
Proof. pose(v:=fun j:nat=>match j with 0=>g|_=>i end).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G V _ v ltac:(intros [|j] _;
 [exact(Workspace.field _ _ _ _ _ 2 L)|exact(Workspace.field _ _ _ _ _ 1 L)])P)as h.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in h.
 exact(imp_elim _ _ _ h L). Qed.
Lemma pack G V H X K C D k
 (act:forall J f,TypingViews.moves G J f->forall i g,derives J(lookup(rn f V)(rn f H)(rn f C)i g)->
 derives J(branches(rn f X)(rn f K)(rn f D)(rn f k)i g)):derives G(mapped V H X K C D k).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply(act _ (fun i=>2+i));[intros A p;apply under,ArithmeticBoundedQuantifierBlocks.push,p|apply here]. Qed.
Theorem use G V H X K C D k i j g(P:derives G(mapped V H X K C D k))
 (B:derives G(ArithmeticIndexBump.bump k i j))(L:derives G(lookup V H C i g)):
 derives G(lookup X K D j g).
Proof. pose(b:=read _ _ _ _ _ _ _ _ _ _ P L);eapply or_elim;[exact B| |].
 all:eapply LookupMap.index;[apply ArithmeticEquality.symmetry;eapply and_right;apply here|].
 - eapply imp_elim;[apply under;exact(and_left _ _ _ b)|eapply and_left;apply here].
 - eapply imp_elim;[apply under;exact(and_right _ _ _ b)|eapply and_left;apply here].
Qed.
Theorem initial G a E j(F:derives G(funded a))(ef:derives G(Le E(a 6)))(jf:derives G(Le j(a 6))):
 derives G(mapped(a 0)(a 1)(a 10)(a 11)E(ext E j)Zero).
Proof. apply pack;intros J f m i g L;unfold ext;rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ F)as Fr;rewrite funded_ren in Fr;pose(b:=fun t=>rn f(a t)).
 apply and_intro;apply imp_intro.
 - apply false_elim;eapply imp_elim;[exact(ArithmeticDiscreteOrder.successor_impossible _ i)|].
   eapply transitive;[apply here|apply zero].
 - apply under;apply(YoungerLookup.grade J b _ _ _ _ Fr);[|exact L].
   repeat apply Conversion.cons_fit;first[exact(m _ ef)|exact(m _ jf)|exact(Conversion.nil_fit _ _)|
     eapply transitive;[exact(Workspace.field _ _ _ _ _ 1 L)|eapply transitive;[apply RawBuild.original_reg,reflexive|exact(RawBuild.reg_room _ _ (base _ _ Fr))]]|
     eapply transitive;[exact(Workspace.field _ _ _ _ _ 2 L)|eapply transitive;[apply RawBuild.original_reg,reflexive|exact(RawBuild.reg_room _ _ (base _ _ Fr))]]].
Qed.
Section Lift.
Context G V R m H X S l K b C D k j
 (old:derives G(TypingProgram.model V R m H))(dst:derives G(TypingProgram.model X S l K))
 (width:derives G(Le V b))(room:derives G(GradeSplice.space X b D j))
 (prior:derives G(mapped V H X K C D k)).
Lemma head g(L:derives G(lookup V H(ext C j)Zero g)):
 derives G(branches X K(ext D j)(Succ k)Zero g).
Proof. apply and_intro;apply imp_intro.
 - apply under;exact(GradeMap.at_head G V R m H X S l K b C D j old dst width room g L).
 - apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ k)|].
   eapply transitive;[apply here|apply zero].
Qed.
Lemma tail i g(L:derives G(lookup V H(ext C j)(Succ i)g)):
 derives G(branches X K(ext D j)(Succ k)(Succ i)g).
Proof.
 pose(q:=VariableContext.tail_grade _ _ _ _ _ _ _ _ _ old L).
 pose(p:=read _ _ _ _ _ _ _ _ _ _ prior q).
 pose(ib:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 q)width).
 pose(gb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 q)width).
 pose(sb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 L)width).
 apply and_intro;apply imp_intro.
 - apply(GradeSplice.install _ false b X S l K D j i g);try solve[apply under;assumption].
   eapply imp_elim;[apply under;exact(and_left _ _ _ p)|apply ArithmeticDiscreteOrder.reflects,here].
 - apply(GradeSplice.install _ false b X S l K D j (Succ i) g);try solve[apply under;assumption].
   eapply imp_elim;[apply under;exact(and_right _ _ _ p)|apply ArithmeticDiscreteOrder.reflects,here].
Qed.
End Lift.
Lemma branches_ren X K D k i g f:rename_formula f(branches X K D k i g)=
 branches(rn f X)(rn f K)(rn f D)(rn f k)(rn f i)(rn f g).
Proof. unfold branches,lookup;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma branches_sub X K D k i g s:subst_formula s(branches X K D k i g)=
 branches(subst_term s X)(subst_term s K)(subst_term s D)(subst_term s k)(subst_term s i)(subst_term s g).
Proof. unfold branches,lookup;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma change_index G X K D k i h g (E:derives G(Eq i h))(P:derives G(branches X K D k i g)):
 derives G(branches X K D k h g).
Proof.
 pose(F:=branches(shift_term X)(shift_term K)(shift_term D)(shift_term k)(Var 0)(shift_term g)).
 pose proof(eq_subst G i h F E)as Q;unfold F,inst in Q;rewrite !branches_sub,!instantiate_shift_term in Q;exact(Q P).
Qed.
Theorem lift G V R m H X S l K b C D k j
 (old:derives G(TypingProgram.model V R m H))(dst:derives G(TypingProgram.model X S l K))
 (width:derives G(Le V b))(room:derives G(GradeSplice.space X b D j))(prior:derives G(mapped V H X K C D k)):
 derives G(mapped V H X K(ext C j)(ext D j)(Succ k)).
Proof.
 apply pack;intros J f mv i g L;unfold ext in *;rewrite ArithmeticBinaryConstructors.binary_rename in L|-*.
 eapply(ArithmeticSortedLookupExtension.split_index J i);[intros B z qty e|intros B z t qty e].
 all:rewrite branches_ren,ArithmeticBinaryConstructors.binary_rename;
   eapply change_index;[apply ArithmeticEquality.symmetry,e|];
   pose proof(qty _ L)as q;unfold lookup in q;rewrite fact_rename in q;cbn[map]in q;rewrite ArithmeticBinaryConstructors.binary_rename in q;
   pose(look:=LookupMap.index _ _ _ _ _ _ _ _ e q);
   pose proof(qty _ (mv _ old))as om;rewrite model_ren in om;rewrite model_ren in om;
   pose proof(qty _ (mv _ dst))as dm;rewrite model_ren in dm;rewrite model_ren in dm;
   pose proof(qty _ (mv _ room))as space;rewrite GradeSplice.space_ren in space;rewrite GradeSplice.space_ren in space.
 - exact(head _ _ _ _ _ _ _ _ _ _ _ _ _ _ om dm (qty _ (mv _ width))space _ look).
 - pose proof(qty _ (mv _ prior))as pre;rewrite mapped_ren in pre;rewrite mapped_ren in pre.
   exact(tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ om dm (qty _ (mv _ width))space pre _ _ look).
Qed.
Print Assumptions initial.
Print Assumptions lift.
Print Assumptions use.
