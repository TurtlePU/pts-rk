(** Accumulated classifier conversion for a processed lambda. Both erasures
    stay in the input table. The signed proof fits the input certificate key
    even when its intermediate observer addresses need a larger table. *)
From Stdlib Require Import List Lia.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptDegreeDescent Require Import StayedLambda.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunction.
From ManuscriptPassLabels Require Import CertificateLabels.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticStructuralCallBounds ArithmeticTreeDeductions
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticNumeralDeductions ArithmeticTermTowerBounds
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeModelCarrier
 ArithmeticCallArguments ArithmeticPositiveMonotonicity ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation L := and_left.
Local Abbreviation R := and_right.
Definition principal (e:env) B := prod (e 12) (e 13) (e 10) B.
Definition evidence (e:env) c B T x y q :=
 Or (Eq (principal e B) T)
 (And (Le q c) (And (fact (e 1) (Succ(e 0)) Code [e 6;principal e B;x])
 (And (fact (e 1) (Succ(e 0)) Code [e 6;T;y])
      (fact (e 16) (Succ(e 15)) Tree [e 6;q;x;y])))).
Definition origin (e:env) c B T :=
 Or (Eq (principal e B) T) (Le (principal e B) c).
Definition stored (e:env) c T B i j p x y q :=
 And (Body.stored e c B i j p) (And (evidence e c B T x y q) (origin e c B T)).
Definition template := stored (fun k=>Var(9+k)) (Var 7)(Var 8)
  (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6).
Definition packet e c T := RoundLogic.locals 7 (e 0) template [c;T] e.
Lemma principal_sub e B f : st f(principal e B)=principal (RoundLogic.mapped(st f)e)(st f B).
Proof. unfold principal,prod,ap,sort;rewrite !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma stored_sub e c T B i j p x y q f : subst_formula f(stored e c T B i j p x y q)=
 stored(RoundLogic.mapped(st f)e)(st f c)(st f T)(st f B)(st f i)(st f j)(st f p)(st f x)(st f y)(st f q).
Proof. unfold stored,evidence,origin;cbn [subst_formula];rewrite Body.stored_sub,!fact_subst;cbn [map];rewrite !principal_sub;reflexivity. Qed.
Lemma fields e c T B i j p x y q : RoundLogic.call template [B;i;j;p;x;y;q;c;T]e=stored e c T B i j p x y q.
Proof. unfold RoundLogic.call,template;rewrite stored_sub;reflexivity. Qed.
Lemma packet_ren e c T f : rename_formula f(packet e c T)=packet(act f e)(rn f c)(rn f T).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G e c T B i j p x y q (body : derives G(Body.stored e c B i j p))
 (ib : derives G(Le i(e 0))) (xb : derives G(Le x(e 0))) (yb : derives G(Le y(e 0)))
 (qb : derives G(Le q(e 0))) (eqn : derives G(evidence e c B T x y q)) (source : derives G(origin e c B T)) : derives G(packet e c T).
Proof.
 pose (row:=L _ _ _(R _ _ _(R _ _ _ body))).
 eapply(RoundLogic.introduce G 7 _ template _ _ (fun k=>nth k[B;i;j;p;x;y;q]Zero)).
 - intros [|[|[|[|[|[|[|k]]]]]]] lim;try lia;first[exact ib|exact xb|exact yb|exact qb|
     exact(Workspace.field _ _ _ _ _ 5 row)|exact(Workspace.field _ _ _ _ _ 6 row)|exact(Workspace.field _ _ _ _ _ 3 row)].
 - change(derives G(RoundLogic.call template [B;i;j;p;x;y;q;c;T]e));rewrite fields;exact(and_intro _ _ _ body (and_intro _ _ _ eqn source)).
Qed.
Lemma read G e c T Z (P:derives G(packet e c T))
 (use:forall J f,TypingViews.moves G J f->forall w:env,
  (forall k,k<7->derives J(Le(w k)(rn f(e 0))))->
  derives J(stored(act f e)(rn f c)(rn f T)(w 0)(w 1)(w 2)(w 3)(w 4)(w 5)(w 6))->
  derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 7 _ template _ _ _ P);intros J f m w bs row.
 cbn [RoundLogic.front seq map List.app]in row;rewrite fields in row;exact(use _ _ m w bs row). Qed.
Definition resources (e:env) := And (Body.models e) (And (model(e 2)(e 3)(Succ(e 2)))
 (And (TypingProgram.model(e 15)(e 3)(Succ(e 2))(e 16)) (Le(Workspace.price(e 0))(e 15)))).
Lemma resources_sub e f : subst_formula f(resources e)=resources(RoundLogic.mapped(st f)e).
Proof. unfold resources,Body.models,TypingProgram.model,CertificateLabels.model,Workspace.price;cbn [subst_formula];
 rewrite ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma resources_ren e f : rename_formula f(resources e)=resources(act f e).
Proof. unfold resources,Workspace.price;cbn [rename_formula];rewrite Body.models_ren,model_rename,TypingViews.model_ren,
 ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Lemma join_size G A B c eq q (cheap:derives G(Le q c)) :
 derives G(Le(binary ETrans q eq)(node CConversion[A;B;c;eq])).
Proof.
 unfold binary,unary,node. apply ArithmeticStructuralCallBounds.pair_monotone;
 [exact(ArithmeticNumeralDeductions.order 25 19 ltac:(lia) G)|].
 cbn [codes]. do 2 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact cheap|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound].
Qed.
Print Assumptions join_size.

Lemma copy G e op xs (M:derives G(resources e))(row:derives G(fact(e 1)(Succ(e 0))op xs)):
 derives G(fact(e 16)(Succ(e 15))op xs).
Proof.
 pose(raw:=L _ _ _(R _ _ _ M)). pose(old:=L _ _ _(L _ _ _ M)).
 pose(dst:=L _ _ _(R _ _ _(R _ _ _ M))).
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 0))(R _ _ _(R _ _ _(R _ _ _ M)))).
 pose(I:=ArithmeticRelativeModelCarrier.included_models G TypingProgram.program _ _ _ _ _ _ _ _ inc
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (reflexive G(e 2)))
 (ArithmeticModelCarrier.original_included _ _ _ _ _ (reflexive G(e 2))raw raw) old dst).
 apply and_intro;[eapply transitive;[exact(L _ _ _ row)|apply ArithmeticSuccessorDeductions.successor_monotone,inc]|
 eapply ArithmeticPositiveMonotonicity.use_included;[exact I|exact(L _ _ _ row)|exact(R _ _ _ row)]].
Qed.

Lemma transitive_row G e q t x y z (M:derives G(resources e))
 (qb:derives G(Le q(e 0)))(xb:derives G(Le x(e 0)))
 (left:derives G(fact(e 16)(Succ(e 15))Tree[e 6;q;x;y]))
 (right:derives G(fact(e 1)(Succ(e 0))Tree[e 6;t;y;z])):
 derives G(fact(e 16)(Succ(e 15))Tree[e 6;binary ETrans q t;x;z]).
Proof.
 pose (a:=fun k=>nth k[e 6;q;t;x;y;z]Zero).
 assert (regs:Workspace.small G a(e 0)).
 { intros [|[|[|[|[|[|j]]]]]];first[exact qb|exact xb|exact(Workspace.field _ _ _ _ _ 0 right)|
   exact(Workspace.field _ _ _ _ _ 1 right)|exact(Workspace.field _ _ _ _ _ 2 right)|
   exact(Workspace.field _ _ _ _ _ 3 right)|destruct j;apply zero]. }
 exact(fst(EquationStorage.store G (e 15)(e 3)(Succ(e 2))(e 16)(e 0) EquationProgram.trans a
 (L _ _ _(R _ _ _(R _ _ _ M)))regs(R _ _ _(R _ _ _(R _ _ _ M)))
 (and_intro _ _ _ left (and_intro _ _ _ (copy _ _ _ _ M right)(eq_reflexivity _ _)))(eq_reflexivity _ _))).
Qed.

Lemma append G e c parent old new final t B i j p x y q l r
 (M:derives G(resources e))(child:derives G(stored e c old B i j p x y q))
 (ib:derives G(Le i(e 0)))(xb:derives G(Le x(e 0)))(qb:derives G(Le q(e 0)))
 (key:derives G(Eq(node CConversion[old;new;c;t])parent))(pb:derives G(Le parent(e 0)))
 (a:derives G(fact(e 1)(Succ(e 0))Code[e 6;old;l]))(b:derives G(fact(e 1)(Succ(e 0))Code[e 6;final;r]))
 (edge:derives G(fact(e 1)(Succ(e 0))Tree[e 6;t;l;r])):derives G(packet e parent final).
Proof.
 pose (lt:=right_equality _ _ _ _ key(child_code G CConversion[old;new;c;t]2 ltac:(cbn;lia))).
 pose (body:=L _ _ _ child).
 assert (body':derives G(Body.stored e parent B i j p)).
 { apply and_intro;[eapply transitive;[exact(L _ _ _ body)|apply ArithmeticCallBounds.forget_successor,lt]|exact(R _ _ _ body)]. }
 assert(paid:derives G(Le(principal e B)parent)).
 { eapply (GradeDispatch.either _ _ _ _ (R _ _ _(R _ _ _ child))); intros J move src.
   - apply (left_equality _ _ _ _ (symmetry _ _ _ src)), ArithmeticCallBounds.forget_successor.
     exact(move _ (right_equality _ _ _ _ key(child_code G CConversion[old;new;c;t]0 ltac:(cbn;lia)))).
   - eapply transitive;[exact src|apply ArithmeticCallBounds.forget_successor;exact(move _ lt)]. }
 eapply (GradeDispatch.either _ _ _ _ (L _ _ _(R _ _ _ child)));intros J m E.
 - apply(put J e parent final B i j p l r t (m _ body')(m _ ib)
     (m _ (Workspace.field _ _ _ _ _ 2 edge))(m _ (Workspace.field _ _ _ _ _ 3 edge))
     (m _ (Workspace.field _ _ _ _ _ 1 edge)));[|apply or_right;exact(m _ paid)].
   apply or_right,and_intro.
   + apply ArithmeticCallBounds.forget_successor;exact(m _ (right_equality _ _ _ _ key(child_code G CConversion[old;new;c;t]3 ltac:(cbn;lia)))).
   + apply and_intro;[|apply and_intro;[exact(m _ b)|exact(m _ (copy _ _ _ _ M edge))]].
     eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply symmetry;exact E|apply eq_reflexivity|exact(m _ a)].
 - pose(first:=L _ _ _(R _ _ _ E)). pose(middle:=L _ _ _(R _ _ _(R _ _ _ E))). pose(path:=R _ _ _(R _ _ _(R _ _ _ E))).
   pose(mm:=m _ M).
   pose(join:=ErasureFunction.unique J (e 2)(e 0)(e 3)(e 1)(e 6)(e 6)old l y
    (L _ _ _(L _ _ _ mm))(L _ _ _(R _ _ _ mm))(m _ a)middle).
   pose(last:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _) join (eq_reflexivity _ _)(m _ edge)).
   pose(cost:=right_equality _ _ _ _ (m _ key)(join_size J old new c t q (L _ _ _ E))).
   apply(put _ e _ _ B i j p x r (binary ETrans q t)(m _ body')(m _ ib)(m _ xb)
      (m _ (Workspace.field _ _ _ _ _ 3 edge))(transitive _ _ _ _ cost(m _ pb)));[|apply or_right;exact(m _ paid)].
   apply or_right,and_intro;[exact cost|apply and_intro;[exact first|apply and_intro;[exact(m _ b)|]]].
   exact(transitive_row _ _ _ _ _ _ _ mm(m _ qb)(m _ xb)path last).
Qed.
