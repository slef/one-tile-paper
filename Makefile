.PHONY: all clean

all: paper.pdf slop.pdf

paper.tex slop.tex: %.tex: %.texlish
	texlish $<

paper.pdf slop.pdf: %.pdf: %.tex paper.bib alpha-key.bst
	latexmk -pdf -interaction=nonstopmode -halt-on-error $<

# Leanquote package, official logo, and licenses from https://github.com/slef/leanquote/tree/806b4936251014d1ce89bb16eada65d2b442b9f0
paper.pdf: OneTile/Abstract.lean leanquote.sty leanquote-logo.pdf

clean:
	latexmk -c paper.tex slop.tex
