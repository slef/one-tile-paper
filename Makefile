.PHONY: all clean

all: paper.pdf slop.pdf

paper.tex slop.tex: %.tex: %.texlish
	texlish $<

paper.pdf slop.pdf: %.pdf: %.tex paper.bib alpha-key.bst
	latexmk -pdf -interaction=nonstopmode -halt-on-error $<

clean:
	latexmk -c paper.tex slop.tex
