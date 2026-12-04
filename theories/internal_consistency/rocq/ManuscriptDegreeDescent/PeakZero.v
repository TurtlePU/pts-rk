(** At peak zero the physical operator spine is neutral. A latent lambda
    at the root is stopped and may still carry a positive head rank. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Export NeutralRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction HeadFacts StoppedHead.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticMaximumFunctionality ArithmeticLeastModelSubstitution
 ArithmeticHornModelSubstitution ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition models (e:env):=And(DegreeCaps.table (e 0)(e 2)(e 3)(e 1))
 (And(model (e 2)(e 3)(Succ(e 2))) (TypingProgram.model (e 4)(e 3)(Succ(e 2))(e 5))).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models;cbn [subst_formula];rewrite table_sub,ArithmeticHornModelSubstitution.original_model_subst;
 unfold TypingProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-(models_sub e),ArithmeticFormulaActions.rename_subst_formula,models_sub;reflexivity. Qed.
Definition goal (strict:bool) X H s:=if strict then inert X H s else stopped X H s.
Definition task (b:bool) (e:env) s h x:=Imp(cap(e 0)(e 1)s h (if b then Zero else x) Zero)
 (Imp(room(e 4)s)(goal b (e 4)(e 5)s)).
Definition schema b:=task b (fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma matrix b e s v:instance 2 schema b e s v=task b e s (v 0)(v 1).
Proof. destruct b;unfold instance,schema,task,cap,goal,inert;cbn [subst_formula];rewrite !fact_subst,room_sub,?stop_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|destruct b;[apply fact_bounded|apply StoppedHead.small]]]. Qed.
Lemma goal_ren b X H t f:rename_formula f(goal b X H t)=goal b (rn f X)(rn f H)(rn f t).
Proof. destruct b;[apply fact_rename|apply stop_ren]. Qed.
Lemma rigid G b V H R m q x y t (neq:q<>lambda)(md:derives G(TypingProgram.model V R m H))
 (eq:derives G(Eq(form q x y)t))(paid:derives G(room V t))
 (op:match q with app=>derives G(inert V H x)|_=>unit end):derives G(goal b V H t).
Proof. destruct b;[|exact(stop G V H q x y t eq op)].
 eapply change_head;[exact eq|]. eapply NeutralRows.neutral;[exact neq|exact md| |exact op].
 eapply subroom;[eapply right_equality;[exact eq|apply reflexive]|exact paid].
Qed.
Lemma child G e s f u l i (H:derives G(past(both 2 schema)e s))
 (parent:derives G(Eq(binary TApp f u)s))(paid:derives G(room(e 4)s))
 (k0:derives G(Eq i Zero))(C:derives G(cap(e 0)(e 1)f l i i)):derives G(inert(e 4)(e 5)f).
Proof.
 pose(v:=fun j=>nth j[l;Zero]Zero).
 assert(lt:derives G(Le(Succ f)s))by(eapply right_equality;[exact parent|apply ArithmeticBinaryConstructors.first_bound]).
 assert(fields:forall j,j<2->derives G(Le(v j)(e 0))).
 { intros [|[|j]] h;try lia;[exact(Workspace.field _ _ _ _ _ 1 C)|apply zero]. }
 pose proof(BoundedWalk.child G 2 schema true e s f v H lt fields)as ih;rewrite matrix in ih.
 eapply imp_elim;[eapply imp_elim;[exact ih|]|eapply subroom;[apply ArithmeticCallBounds.forget_successor,lt|exact paid]].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [f;l;i;i]);[repeat split;first[apply eq_reflexivity|exact k0|exact tt]|exact C].
Qed.
Lemma step G e s h x (b:bool) (M:derives G(models e))(ih:derives G(past(both 2 schema)e s))
 (P:derives G(cap(e 0)(e 1)s h (if b then Zero else x) Zero))(paid:derives G(room(e 4)s)):
 derives G(goal b(e 4)(e 5)s).
Proof.
 eapply (DegreeCaps.inspect _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ M) P).
 intros i J f a mv F K rec raw;rewrite goal_ren.
 pose proof(mv _ M)as N;rewrite models_ren in N. pose(MT:=and_right _ _ _ (and_right _ _ _ N)).
 pose proof(mv _ paid)as pay;rewrite room_ren in pay.
 destruct i.
 - exact(rigid _ b _ _ _ _ universe (a 2) Zero _ ltac:(discriminate) MT (F 0) pay tt).
 - exact(rigid _ b _ _ _ _ index (a 2) Zero _ ltac:(discriminate) MT (F 0) pay tt).
 - exact(rigid _ b _ _ _ _ pi (a 2)(a 3) _ ltac:(discriminate) MT (F 0) pay tt).
 - destruct b;[apply false_elim|exact(stop _ _ _ lambda (a 2)(a 3) _ (F 0) tt)].
   pose proof(ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ N)) (raw 2 _ _ eq_refl))as peak.
   eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[exact(and_left _ _ _ peak)|].
   eapply transitive;[exact K|eapply transitive;[eapply right_equality;[exact(F 2)|apply reflexive]|apply zero]].
 - eapply (rigid _ b _ _ _ _ app (a 2)(a 3) _ ltac:(discriminate) MT (F 0) pay).
   pose proof(mv _ ih)as prior;rewrite past_ren in prior.
   exact(child _ _ _ _ _ _ _ prior (F 0) pay (F 3) (rec 0 _ _ eq_refl)).
Qed.
Lemma advance G e s b (M:derives G(subst_formula e(models Var)))(H:derives G(past(both 2 schema)e s)):
 derives G(instance 2 schema b e s Var).
Proof. rewrite matrix;rewrite models_sub in M;unfold task;do 2 apply imp_intro;
 eapply step;[apply under,under;exact M|apply under,under;exact H|apply under,here|apply here]. Qed.
Theorem run G e (b:bool) s h x (M:derives G(models e))(P:derives G(cap(e 0)(e 1)s h(if b then Zero else x)Zero))
 (paid:derives G(room(e 4)s)):derives G(goal b(e 4)(e 5)s).
Proof.
 pose proof(BoundedWalk.all 2 schema (models Var) small advance G e ltac:(rewrite models_sub;exact M))as A.
 pose proof(all_elim _ _ s A)as row;rewrite prop_inst in row.
 pose(v:=fun j=>nth j[h;if b then Zero else x]Zero).
 assert(B:forall j,j<2->derives G(Le(v j)(e 0))).
 { intros [|[|j]] lim;try lia;[exact(Workspace.field _ _ _ _ _ 1 P)|exact(Workspace.field _ _ _ _ _ 2 P)]. }
 pose proof(BoundedWalk.read G 2 schema b e s v row B)as I;rewrite matrix in I.
 destruct b;exact(imp_elim _ _ _ (imp_elim _ _ _ I P) paid).
Qed.
Theorem from_typing G V D W R X H n E L c s T g h x (caps:derives G(DegreeCaps.table V W R D))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model X R(Succ W)H))
 (degree:derives G(cap V D s h x Zero))(typing:derives G(typed X H n E L c s T g)):
 derives G(stopped X H s).
Proof.
 pose(e:=fun i=>nth i [V;D;W;R;X;H]Zero).
 eapply(run G e false s h x);[apply and_intro;[exact caps|apply and_intro;assumption]|exact degree|exact(typed_room _ _ _ _ _ _ _ _ _ _ typing)].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 15
 (Imp(DegreeCaps.table(Var 14)(Var 12)(Var 11)(Var 13))(Imp(model(Var 12)(Var 11)(Succ(Var 12)))
 (Imp(TypingProgram.model(Var 10)(Var 11)(Succ(Var 12))(Var 9))
 (Imp(cap(Var 14)(Var 13)(Var 4)(Var 1)(Var 0)Zero)
 (Imp(typed(Var 10)(Var 9)(Var 8)(Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2))(stopped(Var 10)(Var 9)(Var 4))))))).
Theorem universal:derives [] sentence.
Proof. do 15 apply all_intro;do 5 apply imp_intro;eapply from_typing;
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Qed.
Print Assumptions run.
Print Assumptions from_typing.
Print Assumptions universal.
