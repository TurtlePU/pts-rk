(** Inputs read from the two actual typing rows. A two-field Context is
    recovered in bank zero, while the receiving operand supplies its scope
    and its classifier's scope at their own query sizes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRawValueBound ArithmeticProjectedRawInput
 ArithmeticSerializationBounds ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticScopeSerialization ArithmeticContextSerialization
 ArithmeticSubstitutionModelRecovery ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction LambdaRule.
From ManuscriptDeletionWalk Require FamilyCut ApplicationScope.
From AgreementIntegration Require AgreementRebase.
From ManuscriptReachBinder Require Context Annotation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation rn:=rename_term.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition old_six (p:RoundLogic.env):=TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1).
Record funding G (p w:RoundLogic.env) v:Type:=Fund {
 source:le G(p 0)v; parent_room:le G(it 112(p 0))(p 3);
 active:le G(w 5)(it 32 v); short_context:le G(w 3)(it 188 v); family:le G(w 7)(it 188 v);
 operands:le G(it 256 v)(p 4); operations:le G(it 512 v)(p 6); scopes:le G(it 768 v)(p 8);
 serialization:le G(ArithmeticSerializationBounds.limit(p 8))(p 10)
}.
Arguments source {_ _ _ _}. Arguments parent_room {_ _ _ _}. Arguments active {_ _ _ _}.
Arguments short_context {_ _ _ _}. Arguments family {_ _ _ _}. Arguments operands {_ _ _ _}.
Arguments operations {_ _ _ _}. Arguments scopes {_ _ _ _}. Arguments serialization {_ _ _ _}.
Lemma height G v i j (small:i<=j):le G(it i v)(it j v).
Proof. apply ArithmeticTermTowerBounds.height_monotone,small. Qed.
Lemma nest G v i j k (small:i+j<=k):le G(it i(it j v))(it k v).
Proof. rewrite <-ArithmeticTermTowerBounds.iterate_add;apply height,small. Qed.
Definition below G v x i (d:le G x v):le G x(it i v):=transitive _ _ _ _ d(ArithmeticTermTowerBounds.increasing i G v).

Record rows G (p a w:RoundLogic.env)v:Type:=Rows {
 length:le G(w 1)v; annotation_size:le G(a 5)v; cutoff:le G(w 2)(w 1);
 parent:derives G(LookupBanks.rows(bank p)0 Context[Succ(w 1);a 1]);
 replacement:derives G(LookupBanks.rows(bank p)2 Scope[w 1;w 5]);
 annotation:derives G(LookupBanks.rows(bank p)4 Scope[Succ(w 1);a 5]);
 telescope:derives G(LookupBanks.rows(bank p)6 Context[w 1;w 3]);
 classifier:derives G(LookupBanks.rows(bank p)6 Scope[w 1;w 7]);
 operand_code:derives G(FamilyCut.has(p 14)(p 15)(w 1)(w 5));
 annotation_code:derives G(FamilyCut.has(p 14)(p 15)(Succ(w 1))(a 5))
}.
Arguments length {_ _ _ _ _}. Arguments annotation_size {_ _ _ _ _}. Arguments cutoff {_ _ _ _ _}.
Arguments parent {_ _ _ _ _}. Arguments replacement {_ _ _ _ _}. Arguments annotation {_ _ _ _ _}.
Arguments telescope {_ _ _ _ _}. Arguments classifier {_ _ _ _ _}. Arguments operand_code {_ _ _ _ _}.
Arguments annotation_code {_ _ _ _ _}.

Lemma move_annotation G V H W R U P X L n n' A (raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (six:derives G(TypingProgram.model V R(Succ W)H))(recv:derives G(TypingProgram.model X P(Succ U)L))
 (wu:le G W U)(vx:le G V X)(dep:derives G(Eq n n'))(h:derives G(FamilyCut.has V H n A)):
 derives G(FamilyCut.has X L n' A).
Proof.
 eapply(FamilyCut.read _ _ _ _ _ _ h);intros J f m y code;rewrite FamilyCut.has_ren.
 pose proof(m _ raw)as a;pose proof(m _ dst)as b;pose proof(m _ six)as c;pose proof(m _ recv)as d.
 rewrite model_rename in a,b;rewrite model_ren in c,d.
 apply(FamilyCut.put _ _ _ _ _ y);eapply transport_input;[exact(m _ dep)|apply eq_reflexivity|].
 exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ a b(m _ wu)c d(m _ vx)code).
Qed.

Theorem build G p a w v (old:derives G(old_six p))(packet:LambdaRule.packet G p a w)
 (F:funding G p w v):rows G p a w v.
Proof.
 destruct packet as [[[[env req]ranks]body]fits].
 pose(req0:=and_left _ _ _ req);pose(B:=raw_banks _ p env).
 pose(R:=model_at B 0 ltac:(cbn;auto));pose(P:=model_at B 10 ltac:(cbn;tauto)).
 pose(T:=receiver _ p 0 _ eq_refl env).
 assert(eq:derives G(Eq(a 0)(Succ(w 1))))by(part req0).
 assert(op:derives G(operand p w))by(part req0).
 assert(fr:derives G(frame p(coords intro_lam a)w))by(part req0).
 pose(wf:=and_right _ _ _(and_right _ _ _(and_right _ _ _ fr))).
 pose(c:=Context.parent_wf _ _ _ _ _ _ _ _ _ _ _ _ _ _ old body).
 pose(e:=Annotation.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ old body).
 pose(d:=ArithmeticCallBounds.forget_successor _ _ _(Workspace.field _ _ _ _ _ 0 body)).
 pose(n:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ eq d))(source F)).
 pose(dd:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G GExtend(a 1)(a 5)))(Workspace.field _ _ _ _ _ 1 body)).
 pose(atag:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G GExtend(a 1)(a 5)))(Workspace.field _ _ _ _ _ 1 body)).
 pose(ann:=transitive _ _ _ _ atag(source F)).
 pose(se:=transitive _ _ _ _(sz _ _ B)(zw _ _ B)).
 pose(opsc:=transitive _ _ _ _(ArithmeticProjectedRawInput.low_cost G(it 32 v))(transitive _ _ _ _(nest G v 153 32 256 ltac:(lia))(operands F))).
 pose(clsc:=transitive _ _ _ _(ArithmeticProjectedRawInput.low_cost G(it 188 v))(transitive _ _ _ _(nest G v 153 188 768 ltac:(lia))(scopes F))).
 pose(pm:=and_left _ _ _ op).
 pose(r10:=transitive _ _ _ _ (operations F)(transitive _ _ _ _(bz _ _ B)(zw _ _ B))).
 pose(r14:=transitive _ _ _ _ r10(transitive _ _ _ _(receiver _ p 7 _ eq_refl env)
   (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(p 22))(receiver _ p 4 _ eq_refl env)))).
 constructor.
 - exact n.
 - exact ann.
 - part req0.
 - eapply two_equal;[exact eq|apply eq_reflexivity|].
   exact(Context.recover _ _ _ _ _ _ _ _ _ _ R old R c(transitive _ _ _ _(Context.basis_price _ _ _ _ d dd)(parent_room F))).
 - exact(ApplicationScope.recover G false _ _ _ _ _ _(it 32 v) _ _ _ _ _ _ _ P T pm (model_at B 2 ltac:(cbn;tauto))opsc(below _ _ _ 32 n)(active F)).
 - eapply two_equal;[exact eq|apply eq_reflexivity|].
   exact(Annotation.scope _ _ _ _ _ _ _ v _ _ R old(model_at B 4 ltac:(cbn;tauto))
    (transitive _ _ _ _(height _ _ 320 512 ltac:(lia))(operations F))(transitive _ _ _ _ d(source F))ann e).
 - exact(Context.recover _ _ _ _ _ _ _ _ _ _ P T(model_at B 6 ltac:(cbn;tauto))wf
    (transitive _ _ _ _(Context.basis_price _ _ _ _ (below _ _ _ 188 n)(short_context F))
      (transitive _ _ _ _(nest _ _ 112 188 768 ltac:(lia))(scopes F)))).
 - exact(ApplicationScope.recover G true _ _ _ _ _ _(it 188 v) _ _ _ _ _ _ _ P T pm (model_at B 6 ltac:(cbn;tauto))clsc(below _ _ _ 188 n)(family F)).
 - exact(Annotation.subject _ _ _ _ _ _ _ _ _ _ _ _ (it 32 v) P T pm
    (transitive _ _ _ _(nest _ _ 290 32 512 ltac:(lia))r10)
    (transitive _ _ _ _(nest _ _ 290 32 512 ltac:(lia))r14)(below _ _ _ 32 n)(active F)).
 - exact(move_annotation _ _ _ _ _ _ _ _ _ _ _ _ R P old T se(receiver _ p 10 _ eq_refl env)eq e).
Qed.
Print Assumptions build.
