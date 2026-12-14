(** One compact scope donor, one raw substitution donor and prescribed raw,
    signed and trace receivers for every depth of the source proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes ArithmeticScopeCarrier
 ArithmeticTermTowerBounds ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticCheckerFacts ArithmeticLogicalDeductions.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassCertificateCost Require Double Rewrite.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedSubstitution Require Export Fold Scopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition credit e n:=Double.ceiling(Add(e 16)n).
Definition domain e:=credit e(Succ(e 0)).
Inductive resource:=old|six0|cuts|receiver|six|traces|old_domain|compact_cuts|cuts_raw|totality|scope_lift|scope_cut|beta_space|scope_bank|leaf_room|operand_room|trace_space|signed_space.
Definition item e tag:=match tag with
|old=>Scopes.frame e
|six0=>Fold.globals e
|cuts=>raw(e 6)(e 7)
|receiver=>raw(e 8)(e 9)
|six=>TypingProgram.model(e 10)(e 9)(Succ(e 8))(e 11)
|traces=>Rewrite.table(e 12)(e 13)
|old_domain=>Le(e 0)(e 6)
|compact_cuts=>Le(e 4)(e 6)
|cuts_raw=>Le(e 6)(e 8)
|totality=>Le(ArithmeticRawSubstitutionModelSyntax.target(e 4))(e 6)
|scope_lift=>Le(ArithmeticShiftEnvelopes.limit(e 4))(e 6)
|scope_cut=>Le(ArithmeticScopeCarrier.scope_limit(e 6))(e 8)
|beta_space=>Le(it 153(e 6))(e 8)
|scope_bank=>Le(Workspace.price(domain e))(e 4)
|leaf_room=>Le(Workspace.price(e 6))(e 14)
|operand_room=>Le(e 15)(e 14)
|trace_space=>Le(it 256(e 14))(e 12)
|signed_space=>Le(Workspace.price(it 32(e 14)))(e 10)
end.
Definition resources:=[old;six0;cuts;receiver;six;traces;old_domain;compact_cuts;cuts_raw;totality;scope_lift;scope_cut;beta_space;scope_bank;leaf_room;operand_room;trace_space;signed_space].
Fixpoint collect e rs:=match rs with []=>Eq Zero Zero|i::t=>And(item e i)(collect e t)end.
Definition setup e:=collect e resources.
Lemma get_at G e n rs i (member:nth_error rs n=Some i)(M:derives G(collect e rs)):derives G(item e i).
Proof. revert rs member M;induction n;intros [|j rs] E M;cbn in E;try discriminate.
 - injection E as <-;exact(and_left _ _ _ M).
 - exact(IHn _ E(and_right _ _ _ M)). Qed.
Definition index i:=match i with old=>0|six0=>1|cuts=>2|receiver=>3|six=>4|traces=>5|old_domain=>6|compact_cuts=>7|cuts_raw=>8|totality=>9|scope_lift=>10|scope_cut=>11|beta_space=>12|scope_bank=>13|leaf_room=>14|operand_room=>15|trace_space=>16|signed_space=>17 end.
Definition get G e i (F:derives G(setup e)):=get_at G e(index i) resources i ltac:(destruct i;reflexivity) F.
Lemma old_sub e f:subst_formula f(Scopes.frame e)=Scopes.frame(RoundLogic.mapped(subst_term f)e).
Proof. unfold Scopes.frame,raw,Workspace.price;cbn[subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma old_ren e f:rename_formula f(Scopes.frame e)=Scopes.frame(RoundLogic.mapped(rename_term f)e).
Proof. unfold Scopes.frame,raw,Workspace.price;cbn[rename_formula];rewrite !model_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma item_sub e i f:subst_formula f(item e i)=item(RoundLogic.mapped(subst_term f)e)i.
Proof. destruct i;cbn[item];try apply old_sub;unfold globals,raw,TypingProgram.model,Workspace.price;
 cbn[subst_formula];rewrite ?Rewrite.table_sub,?ArithmeticLeastModelSubstitution.least_subst,?ArithmeticHornModelSubstitution.relative_operator_subst,
 ?ArithmeticHornModelSubstitution.original_model_subst,?ArithmeticRawSubstitutionModelSyntax.target_subst,?ArithmeticScopeCarrier.scope_limit_subst,
 ?ArithmeticShiftEnvelopes.limit_subst,?ArithmeticTermTowerBounds.iterate_subst,?ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma item_ren e i f:rename_formula f(item e i)=item(RoundLogic.mapped(rename_term f)e)i.
Proof. destruct i;cbn[item];try apply old_ren;unfold globals,raw,Workspace.price;
 cbn[rename_formula];rewrite ?Rewrite.table_ren,?TypingViews.model_ren,?model_rename,?ArithmeticRawSubstitutionModelSyntax.target_rename,
 ?ArithmeticScopeCarrier.scope_limit_rename,?ArithmeticShiftEnvelopes.limit_rename,?ArithmeticTermTowerBounds.iterate_rename,
 ?ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma setup_sub e f:subst_formula f(setup e)=setup(RoundLogic.mapped(subst_term f)e).
Proof. unfold setup;induction resources;cbn[collect subst_formula];[reflexivity|rewrite item_sub,IHl;reflexivity]. Qed.
Lemma setup_ren e f:rename_formula f(setup e)=setup(RoundLogic.mapped(rename_term f)e).
Proof. unfold setup;induction resources;cbn[collect rename_formula];[reflexivity|rewrite item_ren,IHl;reflexivity]. Qed.
