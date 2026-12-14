(** Transport the actual six-rule grade lookups when removing a declaration
    at a variable cutoff. Crossing a binder extends both grade telescopes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticUniversalBlocks ArithmeticSourceModelWitnesses
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
 ArithmeticSortedLookupExtension ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax ArithmeticDomainDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation ext:=TypingProgram.extend. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition point V H C D k a i g:=
 And(Imp(Le(Succ i)k)(Imp(lookup V H C i g)(lookup V H D i g)))
 (And(Imp(lookup V H C k g)(Eq g a))
 (Imp(Le k i)(Imp(lookup V H C(Succ i)g)(lookup V H D i g)))).
Definition mapped b V H C D k a:=ArithmeticBoundedQuantifierBlocks.alls 2 b
 (point(up 2 V)(up 2 H)(up 2 C)(up 2 D)(up 2 k)(up 2 a)(Var 1)(Var 0)).
Lemma point_sub V H C D k a i g f:subst_formula f(point V H C D k a i g)=
 point(st f V)(st f H)(st f C)(st f D)(st f k)(st f a)(st f i)(st f g).
Proof. unfold point,lookup;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma point_ren V H C D k a i g f:rename_formula f(point V H C D k a i g)=
 point(rn f V)(rn f H)(rn f C)(rn f D)(rn f k)(rn f a)(rn f i)(rn f g).
Proof. unfold point,lookup;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma mapped_ren b V H C D k a f:rename_formula f(mapped b V H C D k a)=mapped(rn f b)(rn f V)(rn f H)(rn f C)(rn f D)(rn f k)(rn f a).
Proof. unfold mapped;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma use G b V H C D k a i g (P:derives G(mapped b V H C D k a))(I:derives G(Le i b))(A:derives G(Le g b)):
 derives G(point V H C D k a i g).
Proof.
 pose(v:=fun j:nat=>match j with 0=>g|_=>i end).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G b _ v ltac:(intros [|j] _;[exact A|exact I]) P)as r.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in r;exact r.
Qed.
Lemma pack G b V H C D k a (P:forall J f,mv G J f->forall i g,derives J(Le i(rn f b))->derives J(Le g(rn f b))->
 derives J(point(rn f V)(rn f H)(rn f C)(rn f D)(rn f k)(rn f a)i g)):derives G(mapped b V H C D k a).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce.
 apply(P _ (fun i=>2+i) ltac:(intros A h;apply ArithmeticBoundedQuantifierBlocks.push,h)).
 all:apply ArithmeticClauseAssignments.variable_bound;lia.
Qed.
Lemma initial G b V R m H D a (M:derives G(TypingProgram.model V R m H)):derives G(mapped b V H (ext D a) D Zero a).
Proof.
 apply pack;intros J f v i g I A;unfold ext;rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(v _ M)as mm;rewrite model_ren in mm. apply and_intro;[|apply and_intro].
 - apply imp_intro,false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ i)|].
   eapply transitive;[apply here|apply zero].
 - apply imp_intro;eapply VariableContext.head_grade;[apply under,mm|apply here].
 - apply imp_intro,imp_intro;eapply VariableContext.tail_grade;[apply under,under,mm|apply here].
Qed.
Definition space V b D h:=And (Le D b)(And (Le h b)(Le(Workspace.price b)V)).
Lemma space_ren V b D h f:rename_formula f(space V b D h)=space(rn f V)(rn f b)(rn f D)(rn f h).
Proof. unfold space,Workspace.price;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in pick r].
Lemma install G (new:bool) b V R m H D h i g (M:derives G(TypingProgram.model V R m H))(S:derives G(space V b D h))
 (I:derives G(Le i b))(A:derives G(Le g b))
 (P:derives G(if new then Eq Zero Zero else lookup V H D i g)):
 derives G(lookup V H(ext D h)(if new then Zero else Succ i)(if new then h else g)).
Proof.
 pose(v:=fun j=>nth j [D;h;i;g] Zero).
 assert(small:Workspace.small G v b)by(intros [|[|[|[|j]]]];unfold v;cbn [nth];first[pick S|exact I|exact A|destruct j;apply zero]).
 assert(fit:derives G(Le(Workspace.price b)V))by(pick S).
 assert(bv:derives G(Le b V))by(eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact fit]).
 destruct new;[apply(TypingRows.install _ _ _ _ _ grade_zero v M)|apply(TypingRows.install _ _ _ _ _ grade_next v M)].
 all:try solve[intros j _;eapply transitive;[apply small|exact bv]].
 all:try solve[apply eq_reflexivity|apply and_intro;[exact P|apply eq_reflexivity]].
 - pose proof(Workspace.pay G (invoke Maximum [ext(Var 0)(Var 1);Zero;Var 1]) v b ltac:(vm_compute;lia) small)as p.
   rewrite ArithmeticCallSyntax.invoke_subst in p;cbn [map] in p;unfold ext in p;rewrite ArithmeticContextInsertionSyntax.binary_subst in p.
   exact(transitive _ _ _ _ p fit).
 - pose proof(Workspace.pay G (invoke Maximum [ext(Var 0)(Var 1);Succ(Var 2);Var 3]) v b ltac:(vm_compute;lia) small)as p.
   rewrite ArithmeticCallSyntax.invoke_subst in p;cbn [map] in p;unfold ext in p;rewrite ArithmeticContextInsertionSyntax.binary_subst in p.
   exact(transitive _ _ _ _ p fit).
Qed.

Lemma at_head G b V R m H C D k a h g (M:derives G(TypingProgram.model V R m H))
 (S:derives G(space V b D h))(P:derives G(mapped b V H C D k a))(B:derives G(Le g b)):
 derives G(point V H(ext C h)(ext D h)(Succ k)a Zero g).
Proof.
 pose proof(use _ _ _ _ _ _ _ _ Zero g P (zero _ _) B)as row.
 apply and_intro;[|apply and_intro].
 - apply imp_intro,imp_intro.
   match goal with |-derives ?J _=>
   pose(e:=VariableContext.head_grade J V R m H C h g ltac:(do 2 apply under;exact M)(here _ _)) end.
   eapply(ArithmeticFactTransport.transport _ _ _ _ [ext D h;Zero;h]).
   + split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry,e|exact tt]]].
   + do 2 apply under;eapply(install G true b V R m H D h Zero g M S (zero _ _) B);apply eq_reflexivity.
 - apply imp_intro;eapply imp_elim;[apply under;pick row|].
   eapply VariableContext.tail_grade;[apply under,M|apply here].
 - apply imp_intro,false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ k)|].
   eapply transitive;[apply here|apply zero].
Qed.
Lemma under_index G b V R m H C D k a h j g (M:derives G(TypingProgram.model V R m H))
 (S:derives G(space V b D h))(P:derives G(mapped b V H C D k a))
 (I:derives G(Le j b))(B:derives G(Le g b)):
 derives G(point V H(ext C h)(ext D h)(Succ k)a (Succ j) g).
Proof.
 pose proof(use _ _ _ _ _ _ _ _ j g P I B)as row.
 apply and_intro;[|apply and_intro].
 - apply imp_intro,imp_intro.
   eapply(install _ false b V R m H D h j g);try solve[do 2 apply under;assumption].
   eapply imp_elim;[eapply imp_elim;[do 2 apply under;apply(and_left _ _ _ row)|apply ArithmeticDiscreteOrder.reflects,under,here]|].
   eapply VariableContext.tail_grade;[do 2 apply under;exact M|apply here].
 - apply imp_intro;eapply imp_elim;[apply under;pick row|];eapply VariableContext.tail_grade;[apply under,M|apply here].
 - apply imp_intro,imp_intro.
   eapply(install _ false b V R m H D h j g);try solve[do 2 apply under;assumption].
   eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact(and_right _ _ _ (and_right _ _ _ row))|apply ArithmeticDiscreteOrder.reflects,under,here]|].
   eapply VariableContext.tail_grade;[do 2 apply under;exact M|apply here].
Qed.
Lemma change_index G V H C D k a i j g (E:derives G(Eq i j))(P:derives G(point V H C D k a i g)):
 derives G(point V H C D k a j g).
Proof.
 pose(F:=point(shift_term V)(shift_term H)(shift_term C)(shift_term D)(shift_term k)(shift_term a)(Var 0)(shift_term g)).
 pose proof(eq_subst G i j F E)as eqidx;unfold F,inst in eqidx;rewrite !point_sub,!instantiate_shift_term in eqidx;exact(eqidx P).
Qed.
Theorem lift G b V R m H C D k a h (M:derives G(TypingProgram.model V R m H))
 (S:derives G(space V b D h))(P:derives G(mapped b V H C D k a)):
 derives G(mapped b V H(ext C h)(ext D h)(Succ k)a).
Proof.
 apply pack;intros J f m1 i g I B;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(m1 _ M)as mm;rewrite model_ren in mm.
 pose proof(m1 _ S)as ss;rewrite space_ren in ss.
 pose proof(m1 _ P)as pp;rewrite mapped_ren in pp.
 eapply(ArithmeticSortedLookupExtension.split_index J i);[intros K z mv0 e|intros K z j mv0 e].
 all:rewrite point_ren,!ArithmeticBinaryConstructors.binary_rename;pose proof(mv0 _ mm)as mt;rewrite model_ren in mt;
 pose proof(mv0 _ ss)as st0;rewrite space_ren in st0;pose proof(mv0 _ pp)as pt;rewrite mapped_ren in pt;
 eapply change_index;[apply symmetry,e|].
 - eapply at_head;[exact mt|exact st0|exact pt|exact(mv0 _ B)].
 - eapply under_index;[exact mt|exact st0|exact pt| |exact(mv0 _ B)].
   apply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact e|exact(mv0 _ I)].
Qed.
Definition initial_sentence:=let b:=Var 6 in let V:=Var 5 in let R:=Var 4 in let m:=Var 3 in let H:=Var 2 in
 let D:=Var 1 in let a:=Var 0 in ArithmeticQuantifierBlocks.alls 7
 (Imp(TypingProgram.model V R m H)(mapped b V H(ext D a)D Zero a)).
Definition lift_sentence:=let b:=Var 9 in let V:=Var 8 in let R:=Var 7 in let m:=Var 6 in let H:=Var 5 in
 let C:=Var 4 in let D:=Var 3 in let k:=Var 2 in let a:=Var 1 in let h:=Var 0 in
 ArithmeticQuantifierBlocks.alls 10 (Imp(TypingProgram.model V R m H)(Imp(space V b D h)
 (Imp(mapped b V H C D k a)(mapped b V H(ext C h)(ext D h)(Succ k)a)))).
Theorem initial_uniform:derives [] initial_sentence.
Proof. do 7 apply all_intro;apply imp_intro;eapply initial;apply here. Qed.
Theorem lift_uniform:derives [] lift_sentence.
Proof. do 10 apply all_intro;do 3 apply imp_intro;eapply lift;[apply under,under,here|apply under,here|apply here]. Qed.
Print Assumptions initial_uniform.
Print Assumptions lift_uniform.
