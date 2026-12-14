(** Both children of an actual marked copy inherit the same source path.
    In a binder body, the original declaration extends the actual context
    and the physical replacement is the shift obtained by inverting that copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedStampViews
 ArithmeticOccurrenceApplicationImages ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction ArithmeticFusedOccurrenceCopyBinderParts ArithmeticRankedRedexProgram
 ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedContext ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedContextDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pos:=ArithmeticFusedSelectedContext.position. Local Abbreviation state:=ArithmeticFusedSelectedContext.state.
Local Abbreviation loc:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Local Abbreviation app:=(binary TApp). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation xt:=(binary GExtend). Local Abbreviation val:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions. Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.source_table. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Definition separated X P w N E b k n x t l u m:=And(state X P w N E b n x)
 (And(sel(obs X)(selections X)N k t l(w 7))(ArithmeticOccurrenceCopyDescent.move(box w)k x(w 6)t l u m)).
Theorem application_at G X P w N E b0 k n x f a j l r y m z (M:derives G(ready X))(B:derives G(cm(box w)))
 (O:derives G(separated X P w N E b0 k n x(app f a)(stamp j l r)y m))
 (go:forall J g u v b c,loc G J g->derives J(Eq(rn g y)(app u v))->derives J(Eq(rn g m)(stamp(rn g j)b c))->
  derives J(separated(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g b0)(rn g k)(rn g n)(rn g x)(rn g f)(rn g l)u b)->
  derives J(separated(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g b0)(rn g k)(rn g n)(rn g x)(rn g a)(rn g r)v c)->derives J(rename_formula g z)):derives G z.
Proof.
 pose (bd:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 pose (guards:=ArithmeticSelectedStampViews.application G (ArithmeticSelectedStampStorage.size(obs X))(selections X)(syntax_bound(obs X))(syntax_table(obs X))N k f a l r j(w 7)bd (and_left _ _ _(and_right _ _ _ O))).
 eapply (ArithmeticOccurrenceApplicationImages.children G (box w)k x(w 6)f a l r j y m);[exact B|do 2 eapply and_right;exact O|].
 intros J g u v b c ext term0 label0 lhs rhs;pose proof (ext _ guards)as both;cbn [rename_formula]in both;rewrite !ArithmeticSelectedStampProgram.selected_rename in both.
 pose proof (ext _ (and_left _ _ _ O))as ctx;rewrite ArithmeticFusedSelectedContext.state_ren in ctx.
 eapply (go J g u v b c ext term0 label0);apply and_intro;[exact ctx|apply and_intro;[eapply and_left;exact both|exact lhs]|exact ctx|apply and_intro;[eapply and_right;exact both|exact rhs]].
Qed.
Theorem binder_at G X P w N E b0 k n x A t a i T old ty j b l r bit U V v o l' r' z
 (M:derives G(ready X))(C:derives G(cond P))(cap:derives G(Le(normal_bound(obs X))(base P)))
 (base_ty:derives G(val(obs X)(w 0)(w 1)old ty))
 (sc:derives G(ArithmeticCheckerFacts.fact(src P)(Succ(base P))Scope[w 3;w 5]))
 (B:derives G(cm(box w)))(na:derives G(norm(obs X)N A))(sa:derives G(sorted(obs X)N E A a i))
 (ch:derives G(val(obs X)(Succ N)(xt E A)t T))
 (O:derives G(separated X P w N E b0 k n x(binary(tag bit)A t)(bind j b l r)(binary(tag bit)U V)(bind v o l' r')))
 (go:forall J g y,loc G J g->derives J(ArithmeticOccurrenceBinderAction.raised(box(rr g w))(rn g x)y)->
  derives J(separated(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g b0)(rn g k)(rn g n)(rn g x)(rn g A)(rn g l)(rn g U)(rn g l'))->
  derives J(separated(ren g X)(rp g P)(rr g w)(Succ(rn g N))(xt(rn g E)(rn g A))(Succ(rn g b0))(Succ(rn g k))(Succ(rn g n))y(rn g t)(rn g r)(rn g V)(rn g r'))->
  derives J(rename_formula g z)):derives G z.
Proof.
 pose (bd:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 pose (guards:=ArithmeticSelectedStampViews.binder G (ArithmeticSelectedStampStorage.size(obs X))(selections X)(syntax_bound(obs X))(syntax_table(obs X))N k A t l r j b(w 7)bit bd (and_left _ _ _(and_right _ _ _ O))).
 eapply(ArithmeticFusedOccurrenceCopyBinderParts.children G(box w)k x(w 6)A t l r j b bit U V v o l' r' z);[exact B|do 2 eapply and_right;exact O|].
 intros J g y ext imgs;pose proof(ext _ guards)as guard;cbn [rename_formula]in guard;rewrite !ArithmeticSelectedStampProgram.selected_rename in guard.
 pose proof (ext _ (and_left _ _ _ O))as ctx;rewrite ArithmeticFusedSelectedContext.state_ren in ctx.
 pose proof(ext _ M)as mx;rewrite ArithmeticSelectedStampLeaves.ready_ren in mx.
 pose proof(ext _ C)as cc;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in cc.
 pose proof(ext _ base_ty)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ty0.
 pose proof(ext _ sc)as source0;rewrite ArithmeticCheckerFacts.fact_rename in source0.
 pose proof(ext _ B)as bm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in bm.
 pose proof(ext _ na)as na0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na0.
 pose proof(ext _ sa)as sa0;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in sa0.
 pose proof(ext _ ch)as child;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in child.
 eapply (go J g y ext);[field imgs|apply and_intro;[exact ctx|apply and_intro;[eapply and_left;exact guard|field imgs]]|].
 apply and_intro;[eapply(ArithmeticFusedSelectedContext.advance J(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g b0)(rn g n)(rn g x)y(rn g old)(rn g ty)(rn g A)(rn g a)(rn g i)(rn g t)(rn g T));
  [exact mx|exact cc|exact(ext _ cap)|exact ty0|exact source0|exact bm|exact ctx|field imgs|exact na0|exact sa0|exact child]|
  apply and_intro;[eapply and_right;exact guard|field imgs]].
Qed.
Theorem application G X P w N E k n x f a j l r y m z (M:derives G(ready X))(B:derives G(cm(box w)))
 (O:derives G(pos X P w N E k n x(app f a)(stamp j l r)y m))
 (go:forall J g u v b c,loc G J g->derives J(Eq(rn g y)(app u v))->derives J(Eq(rn g m)(stamp(rn g j)b c))->
  derives J(pos(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g k)(rn g n)(rn g x)(rn g f)(rn g l)u b)->
  derives J(pos(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g k)(rn g n)(rn g x)(rn g a)(rn g r)v c)->derives J(rename_formula g z)):derives G z.
Proof. exact(application_at G X P w N E k k n x f a j l r y m z M B O go). Qed.
Theorem binder G X P w N E k n x A t a i T old ty j b l r bit U V v o l' r' z
 (M:derives G(ready X))(C:derives G(cond P))(cap:derives G(Le(normal_bound(obs X))(base P)))
 (base_ty:derives G(val(obs X)(w 0)(w 1)old ty))
 (sc:derives G(ArithmeticCheckerFacts.fact(src P)(Succ(base P))Scope[w 3;w 5]))
 (B:derives G(cm(box w)))(na:derives G(norm(obs X)N A))(sa:derives G(sorted(obs X)N E A a i))
 (ch:derives G(val(obs X)(Succ N)(xt E A)t T))
 (O:derives G(pos X P w N E k n x(binary(tag bit)A t)(bind j b l r)(binary(tag bit)U V)(bind v o l' r')))
 (go:forall J g y,loc G J g->derives J(ArithmeticOccurrenceBinderAction.raised(box(rr g w))(rn g x)y)->
  derives J(pos(ren g X)(rp g P)(rr g w)(rn g N)(rn g E)(rn g k)(rn g n)(rn g x)(rn g A)(rn g l)(rn g U)(rn g l'))->
  derives J(pos(ren g X)(rp g P)(rr g w)(Succ(rn g N))(xt(rn g E)(rn g A))(Succ(rn g k))(Succ(rn g n))y(rn g t)(rn g r)(rn g V)(rn g r'))->
  derives J(rename_formula g z)):derives G z.
Proof. exact(binder_at G X P w N E k k n x A t a i T old ty j b l r bit U V v o l' r' z M C cap base_ty sc B na sa ch O go). Qed.
End ArithmeticFusedSelectedContextDescent.
Print Assumptions ArithmeticFusedSelectedContextDescent.application.
Print Assumptions ArithmeticFusedSelectedContextDescent.binder.
