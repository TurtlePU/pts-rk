From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptShiftNodes Require Space Graph Edges.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationOperator Require Tiles.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Bank Actions Allocate.
From ManuscriptStandaloneWeak Require Site Fixed Operations.
From ManuscriptShiftInduction Require Walk Selected Formation Banks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tagger W H:=(SubjectTags.model(Storage.ceiling W)H).
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
From ManuscriptCutOffset Require Hidden.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftAllocator Require Receiver Point.
Local Abbreviation height:=Site.height.
Local Abbreviation width:=Workspace.price.

Lemma auxiliary_ren W h S v f:rename_formula f(Banks.auxiliary W h S v)=
 Banks.auxiliary(rn f W)(rn f h)(rn f S)(act f v).
Proof.
 pose(e:=fun i=>nth i[Zero;W;Zero;Zero;Zero;Board.Q W h;S]Zero).
 change(rename_formula f(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v))=Banks.auxiliary(rn f W)(rn f h)(rn f S)(act f v)).
 rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,Hidden.bank_ren.
 unfold Actions.small;change(ArithmeticOffsetSubstitutionSetup.conditions
  (Bank.instance(rn f W)(rn f(Board.Q W h))(rn f S)(act f v))=Banks.auxiliary(rn f W)(rn f h)(rn f S)(act f v)).
 rewrite Board.q_ren;reflexivity.
Qed.
Definition consume G B R a Z:=forall J f,mv G J f->forall S D O T U N,
 let W:=width(rn f B) in let b:=act f a in let Q:=Board.Q W(height b) in
 let e:=Point.board W(rn f R)b S D O T U N in
 le J S(cap Q)->le J D(cap(Board.V W(height b)))->derives J(Receiver.bill W Q T U N)->
 Point.result J e b->derives J(rename_formula f Z).

Theorem from_rows G B R V H a Z (W:=width B)(handlers:Walk.observations Schema.K Models.X)
 (rows:Site.rows G W R V H a)(src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))
 (old:le G V W)(fits:forall i,i<17->le G(a i)B)(use:consume G B R a Z):derives G Z.
Proof.
 eapply(Banks.open_tables G W(height a));intros J f mf S D O v sb db tables bank.
 eapply(Receiver.allocate J(rn f W)(Board.Q(rn f W)(rn f(height a)))S);intros I g mg T U N tags fees.
 pose(l:=fun i=>g(f i)). assert(m:mv G I l)by(intros A p;pose proof(mg _ (mf _ p))as q;rewrite ArithmeticDomainSyntax.rename_formula_comp in q;exact q).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ tables)as tt;rewrite Banks.models_ren,!ArithmeticEquality.rename_term_comp in tt.
 pose proof(mg _ bank)as aux;rewrite auxiliary_ren,!ArithmeticEquality.rename_term_comp in aux.
 rewrite Board.q_ren,!ArithmeticEquality.rename_term_comp in tags,fees.
 pose proof(m _ src)as source;rewrite model_rename in source.
 pose proof(m _ dim)as md;rewrite Depth.model_ren in md.
 apply(use I l m(rn g S)(rn g D)(rn g O)T U N).
 - pose proof(mg _ sb)as bound;change(le I(rn g S)(cap(rn g(Board.Q(rn f W)(rn f(height a))))))in bound.
   rewrite Board.q_ren,!ArithmeticEquality.rename_term_comp in bound;exact bound.
 - pose proof(mg _ db)as bound;change(le I(rn g D)(cap(rn g(Board.V(rn f W)(rn f(height a))))))in bound.
   rewrite Board.v_ren,!ArithmeticEquality.rename_term_comp in bound;exact bound.
 - exact fees.
 - exact(Point.at_tables I(rn l B)(rn l R)(rn l V)(rn l H)(act l a)(rn g S)(rn g D)(rn g O)T U N(act g v)
    handlers(ManuscriptStandaloneWeak.Site.move _ _ _ _ _ _ _ _ m rows)source md(m _ old)(fun i hi=>m _ (fits i hi))tt aux tags).
Qed.
Print Assumptions from_rows.
