(** The old checker can be smaller than the artificial context in the one-edge
    cut prefix. Rebase once, then allocate independent raw, depth and offset tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticIteratedEnvironmentBounds ArithmeticTermTowerBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From SourceInduction Require OriginalPackets.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Allocate Bank Price.
From ManuscriptFormationOperator Require Tiles.
From ManuscriptFormationHeight Require Depth.
From ManuscriptStandaloneWeak Require Site Fixed Receipt.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation price:=Workspace.price.
Definition result W a:=Receipt.result(Board.Q W(ManuscriptStandaloneWeak.Site.height a))(Board.V W(ManuscriptStandaloneWeak.Site.height a))(ManuscriptStandaloneWeak.Site.out a)(ManuscriptStandaloneWeak.Site.height a).
Lemma moved W a f:rename_formula f(result W a)=result(rn f W)(act f a).
Proof. unfold result,ManuscriptStandaloneWeak.Site.height,ManuscriptStandaloneWeak.Site.out;rewrite Receipt.moved,Board.q_ren,Board.v_ren,
 ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem write G B R V H a S D K (W:=price B)(e:=Fixed.env W R a S D K)
 (rows:ManuscriptStandaloneWeak.Site.rows G W R V H a)(raw:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))
 (old:derives G(Le V W))(fits:forall i,i<17->derives G(Le(a i)B))
 (tabs:derives G(Three.models(e 5)(e 3)(e 19)S D K)):derives G(Fixed.result W S D a).
Proof.
 pose(fund:=Tiles.ready G W R(ManuscriptStandaloneWeak.Site.height a)S D K tabs).
 pose(dst:=and_left _ _ _ tabs);pose(fees:=and_right _ _ _ fund).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))(and_left _ _ _(and_right _ _ _ fees))).
 eapply(Allocate.with_bank G W(e 5)S _ dst (transitive _ _ _ _ (Price.scheduled G W)bq)).
 intros J f m v bank;rewrite Fixed.moved.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose proof(m _ tabs)as tables;change(derives J(rename_formula f(Three.models(Board.Q W(ManuscriptStandaloneWeak.Site.height a))
    (Board.V W(ManuscriptStandaloneWeak.Site.height a))(Bank.images W)S D K)))in tables.
 unfold Three.models in tables;cbn [rename_formula]in tables;rewrite model_rename,Depth.model_ren,ArithmeticOffsetShiftProgram.model_rename in tables.
 change(derives J(ArithmeticOffsetSubstitutionSetup.conditions
   (Bank.instance(rn f W)(rn f(Board.Q W(ManuscriptStandaloneWeak.Site.height a)))(rn f S)v)))in bank.
 rewrite Board.q_ren in bank. rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tables.
 exact(Fixed.run J(rn f B)(rn f R)(rn f V)(rn f H)(act f a)(rn f S)(rn f D)(rn f K)v
   (ManuscriptStandaloneWeak.Site.move _ _ _ _ _ _ _ _ m rows)src dim'(m _ old)(fun i hi=>m _ (fits i hi))tables bank).
Qed.

Theorem tables G B R V H a (W:=price B)(rows:ManuscriptStandaloneWeak.Site.rows G W R V H a)(raw:derives G(model W R(Succ W)))
 (dim:derives G(Depth.model V H))(old:derives G(Le V W))(fits:forall i,i<17->derives G(Le(a i)B)):
 derives G(result W a).
Proof.
 eapply(Tiles.open_tables G(Board.Q W(ManuscriptStandaloneWeak.Site.height a))(Board.V W(ManuscriptStandaloneWeak.Site.height a))(Bank.images W)).
 intros J f m S D K sb db tabs;rewrite moved.
 rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tabs;rewrite Board.q_ren in sb;rewrite Board.v_ren in db.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dim)as md;rewrite Depth.model_ren in md.
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J(Board.Q(rn f W)(ManuscriptStandaloneWeak.Site.height(act f a)))).
 apply(Receipt.put _ _ _ _ _ S D (and_left _ _ _ tabs)(and_left _ _ _(and_right _ _ _ tabs))
   (transitive _ _ _ _ sb (ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv))db).
 exact(write J(rn f B)(rn f R)(rn f V)(rn f H)(act f a)S D K(ManuscriptStandaloneWeak.Site.move _ _ _ _ _ _ _ _ m rows)
   src md(m _ old)(fun i hi=>m _ (fits i hi))tabs).
Qed.

Definition width W V:=price(Add W V).
Theorem from_rows G W R V H a (src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))(rows:ManuscriptStandaloneWeak.Site.rows G W R V H a):
 derives G(result(width W V)a).
Proof.
 pose(b:=Add W V);pose(s:=ArithmeticTermTowerBounds.increasing 256 G b).
 pose(w:=transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G W V)s).
 pose(v:=transitive _ _ _ _(ArithmeticDigitBounds.extend_left G W V)s).
 eapply(OriginalPackets.at_model G(width W V));intros J f R' m room raw;rewrite moved.
 pose proof(m _ src)as old;rewrite model_rename in old;pose proof(m _ dim)as md;rewrite Depth.model_ren in md.
 apply(tables J(rn f b)R'(rn f V)(rn f H)(act f a)
   (ManuscriptStandaloneWeak.Site.widen _ _ _ _ _ _ _ _ old raw(m _ w)(ManuscriptStandaloneWeak.Site.move _ _ _ _ _ _ _ _ m rows))raw md(m _ v)).
 intros i hi;exact(m _ (ManuscriptStandaloneWeak.Site.fits _ _ _ _ _ _ rows i hi)).
Qed.
Print Assumptions from_rows.
