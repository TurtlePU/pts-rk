(** Principal substitution at depth zero in one original raw model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticProjectedRawInput
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDeletionWalk Require ApplicationScope.
From ManuscriptReachRaw Require Cuts MarkLogic Induction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation paired:=CertificateLabels.paired.
Definition base V W L:=Add(Add V W)L.
Definition width V W L:=Cuts.width(base V W L).
Definition args n u hm b hb A:=fun i=>nth i[n;u;hm;b;hb;A]Zero.
Definition params V H W R L K U P B:=fun i=>nth i[V;H;R;W;L;K;U;P;B]Zero.
Lemma old_sizes G V W L:(le G V(base V W L)*le G W(base V W L)*le G L(base V W L))%type.
Proof.
 pose(first:=ArithmeticAdditionCancellation.extend_right G(Add V W)L).
 exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G V W)first,
   transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G V W)first,ArithmeticDigitBounds.extend_left G(Add V W)L).
Qed.
Lemma scope_room G B:le G(ArithmeticScopeCarrier.scope_limit B)(Cuts.width B).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.scope_limit(Var 0)) G (fun _=>B) B(fun _=>reflexive _ _))as d.
 rewrite ArithmeticScopeCarrier.scope_limit_subst in d;eapply transitive;[exact d|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma worlds G V H W R L K U P
 (raw:derives G(model W R(Succ W)))(labs:derives G(CertificateLabels.model L K))
 (dst:derives G(model U P(Succ U)))(room:le G(width V W L)U):
 derives G(MarkLogic.setup(params V H W R L K U P(base V W L))).
Proof.
 destruct(old_sizes G V W L)as [[sv sw]sl].
 pose(wu:=transitive _ _ _ _ sw(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 153 G(base V W L))room)).
 unfold MarkLogic.setup;apply and_intro;[exact labs|apply and_intro];[exact raw|apply and_intro];[exact dst|].
 repeat apply and_intro;first[exact sv|exact wu|exact sl|exact(transitive _ _ _ _ (scope_room _ _)room)|exact room].
Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma scope_wires G p n D E c s h T g
 (six:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(pool:derives G(MarkLogic.setup p))
 (pair:derives G(paired(p 4)(p 5)(p 0)(p 1)n D E c s h T g)):
 (ArithmeticProjectedRawInput.scoped G n s*ArithmeticProjectedRawInput.scoped G n h*
 ArithmeticProjectedRawInput.scoped G n T)%type.
Proof.
 pose(old:=and_left _ _ _ pair);assert(src:derives G(model(p 3)(p 2)(Succ(p 3))))by(part pool).
 assert(dst:derives G(model(p 6)(p 7)(Succ(p 6))))by(part pool).
 assert(vb:le G(p 0)(p 8))by(part pool).
 pose(fld:=fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i old)vb).
 pose(r:=transitive _ _ _ _ (ArithmeticProjectedRawInput.low_cost G(p 8))ltac:(part pool):le G _ (p 6)).
 pose(full:=ApplicationScope.recover G false _ _ _ _ _ _ (p 8)n D E c s T g src six old dst r(fld 0)(fld 4)).
 pose(family:=ApplicationScope.recover G true _ _ _ _ _ _ (p 8)n D E c s T g src six old dst r(fld 0)(fld 5)).
 pose(marks:=Induction.from_pair _ _ _ _ _ _ _ _ _ _ six pool pair).
 split;[split|];exists(p 6),(p 7);split;assumption.
Qed.
Theorem at_width G V H W R L K n D E A i cb b hb B g q u hm P
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(labs:derives G(CertificateLabels.model L K))
 (body:derives G(paired L K V H(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)cb b hb B g))
 (arg:derives G(paired L K V H n D E q u hm A i))
 (dst:derives G(model(width V W L)P(Succ(width V W L)))):
 derives G(Cuts.results(width V W L)P(args n u hm b hb B)).
Proof.
 pose(p:=params V H W R L K(width V W L)P(base V W L)).
 pose(env:=worlds G V H W R L K(width V W L)P raw labs dst(reflexive _ _)).
 destruct(scope_wires G p _ _ _ _ _ _ _ _ six env body)as [[sb sh]sT].
 destruct(scope_wires G p _ _ _ _ _ _ _ _ six env arg)as [[su sm]sA].
 destruct(old_sizes G V W L)as [[sv _]sl].
 pose(t:=and_left _ _ _ body);pose(a:=and_left _ _ _ arg);pose(mb:=and_right _ _ _ body);pose(ma:=and_right _ _ _ arg).
 apply(Cuts.make G(base V W L)P _ dst);[exact(su,sm,sb,sh,sT)|].
 intros [|[|[|[|[|[|j]]]]]] small;try lia;cbn [args nth].
 all: first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 a)sv)
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 a)sv)
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 ma)sl)
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 t)sv)
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 mb)sl)
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 5 t)sv)].
Qed.
Print Assumptions at_width.

Lemma width_ren V W L f:rn f(width V W L)=width(rn f V)(rn f W)(rn f L).
Proof. unfold width,Cuts.width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma labels_sub L K t:subst_formula t(CertificateLabels.model L K)=CertificateLabels.model(subst_term t L)(subst_term t K).
Proof. unfold CertificateLabels.model;rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma labels_ren L K f:rename_formula f(CertificateLabels.model L K)=CertificateLabels.model(rn f L)(rn f K).
Proof. pose(e:=fun i=>nth i[L;K]Zero).
 change(CertificateLabels.model L K)with(CertificateLabels.model(subst_term e(Var 0))(subst_term e(Var 1))).
 rewrite <-labels_sub,ArithmeticFormulaActions.rename_subst_formula,labels_sub;reflexivity. Qed.
Lemma bounds G U P a s h T (cuts:derives G(Cuts.rows U P a s h T)):
 (le G s U * le G h U * le G T U)%type.
Proof. exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _ cuts),
 Workspace.field _ _ _ _ _ 3(and_left _ _ _(and_right _ _ _ cuts)),Workspace.field _ _ _ _ _ 3(and_right _ _ _(and_right _ _ _ cuts))). Qed.
Theorem from_pairs G V H W R L K n D E A i cb b hb B g q u hm Z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(labs:derives G(CertificateLabels.model L K))
 (body:derives G(paired L K V H(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)cb b hb B g))
 (arg:derives G(paired L K V H n D E q u hm A i))
 (use:forall J f,moves G J f->forall P s h T,
  derives J(model(rn f(width V W L))P(Succ(rn f(width V W L))))->
  derives J(Cuts.rows(rn f(width V W L))P(act f(args n u hm b hb B))s h T)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(width V W L));intros J f P m fresh.
 rewrite width_ren in fresh.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ six)as types;rewrite model_ren in types.
 pose proof(m _ labs)as labels;rewrite labels_ren in labels.
 pose proof(m _ body)as b0;pose proof(m _ arg)as a0;
 unfold CertificateLabels.paired,typed,CertificateLabels.row in b0,a0;
 cbn [rename_formula]in b0,a0;rewrite !fact_rename in b0,a0;
 cbn [map rename_term] in b0,a0.
 unfold TypingProgram.extend in b0;rewrite !ArithmeticBinaryConstructors.binary_rename in b0.
 pose(out:=at_width J _ _ _ _ _ _ (rn f n)(rn f D)(rn f E)(rn f A)(rn f i)(rn f cb)(rn f b)(rn f hb)(rn f B)(rn f g)
  (rn f q)(rn f u)(rn f hm)P src types labels b0 a0 fresh).
 eapply(Cuts.read _ _ _ _ _ out);intros I k l s h T rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m l)(rn k P)s h T).
 - pose proof(l _ fresh)as M;rewrite model_rename in M;cbn [rename_term]in M;rewrite !width_ren in M;rewrite width_ren;rewrite !rename_term_comp in M;exact M.
 - unfold Cuts.rows,args,mapped in rows|-*;cbn [nth] in *;rewrite width_ren in rows|-*;rewrite !rename_term_comp in rows;exact rows.
Qed.
Print Assumptions from_pairs.
